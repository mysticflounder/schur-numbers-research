"""Exact profile-filtered terminal-set CNF; no SAT solve is run here."""
import argparse
import importlib.util
from math import comb
from pathlib import Path

from pysat.formula import CNF

BASE = Path("research/obstruction-closure-matrix/saturated-terminal-sat/generate.py")
spec = importlib.util.spec_from_file_location("terminal_base", BASE)
module = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(module)


def exact_thresholds(cnf: CNF, variables: list[int], bound: int) -> list[int]:
    """Return variables exactly equivalent to sum(variables) >= j, j=1..bound."""
    if not variables or not 1 <= bound <= len(variables):
        raise ValueError("require nonempty variables and 1 <= bound <= their count")
    row = [variables[0]]
    for index, x in enumerate(variables[1:], start=2):
        new = []
        for j in range(1, min(index, bound) + 1):
            w = cnf.nv + 1
            if j == 1:
                a = row[0]
                cnf.extend([[-a, w], [-x, w], [-w, a, x]])
            elif j == index:
                b = row[j - 2]
                cnf.extend([[-b, -x, w], [-w, b], [-w, x]])
            else:
                a, b = row[j - 1], row[j - 2]
                cnf.extend([[-a, w], [-b, -x, w], [-w, a, b], [-w, a, x]])
            new.append(w)
        row = new
    return row


def unequal(count_ge: list[int], value: int) -> list[int]:
    """Clause literals expressing that a bounded count is not value."""
    if not 0 <= value < len(count_ge):
        raise ValueError("count needs indicators for value and value+1")
    return ([-count_ge[value - 1]] if value else []) + [count_ge[value]]


def slack(k: int, h: int, ell: int) -> int:
    m = k - 1 - h
    return m + h * (m + ell) + comb(m + 1, 2) - comb(ell + 1, 2) - (272 - h)


def profile_admissible(k: int, h: int, ell: int) -> bool:
    m = k - 1 - h
    if not (0 <= h <= {25: 13, 26: 16}[k] and 0 <= ell <= m):
        return False
    r = m - ell
    return slack(k, h, ell) >= min(ell, r) * min(h, max(ell, r))


def restrict_profiles(cnf: CNF, n: int, high: list[int], low: list[int],
                      max_high: int, forbidden: list[tuple[int, int, int]],
                      max_k_indicator: int, max_low_indicator: int) -> None:
    """Forbid (size, high count, low count) triples using exact indicators."""
    total_ge = exact_thresholds(cnf, list(range(1, n + 1)), max_k_indicator)
    high_ge = exact_thresholds(cnf, high, max_high + 1)
    low_ge = exact_thresholds(cnf, low, max_low_indicator)
    cnf.append([-high_ge[max_high]])
    for k, h, ell in forbidden:
        cnf.append(unequal(total_ge, k) + unequal(high_ge, h) + unequal(low_ge, ell))


def target() -> tuple[CNF, int]:
    n = 546
    formula = module.encode(n, 25, 26)
    forbidden = [(k, h, ell) for k in (25, 26) for h in range(17)
                 for ell in range(26) if not profile_admissible(k, h, ell)]
    restrict_profiles(formula, n, list(range(274, 546)), list(range(1, 136)),
                      16, forbidden, 27, 26)
    return formula, len(forbidden)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    cnf, excluded = target()
    with args.output.open("w", encoding="ascii", newline="\n") as output:
        cnf.to_fp(output)
    print(f"variables={cnf.nv} clauses={len(cnf.clauses)} forbidden_profiles={excluded}")


if __name__ == "__main__":
    main()
