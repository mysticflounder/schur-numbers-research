"""Brute-force fixed-membership tests of exact counters and profile filters."""
from itertools import combinations_with_replacement

from pysat.formula import CNF
from pysat.solvers import Solver

from generate import exact_thresholds, module, restrict_profiles


def valid(n: int, selected: set[int], lo: int, hi: int) -> bool:
    def free(a: set[int]) -> bool:
        return all(x + y not in a for x, y in combinations_with_replacement(a, 2))
    return (n in selected and lo <= len(selected) <= hi and free(selected) and
            all(not free(selected | {z}) for z in range(1, n + 1) if z not in selected))


def assignment(n: int, bits: int) -> list[int]:
    return [i if bits & (1 << (i - 1)) else -i for i in range(1, n + 1)]


def counters() -> int:
    checks = 0
    for n in range(1, 9):
        for bound in range(1, n + 1):
            cnf = CNF()
            cnf.nv = n
            rhs = exact_thresholds(cnf, list(range(1, n + 1)), bound)
            with Solver(name="cadical195", bootstrap_with=cnf.clauses) as solver:
                for bits in range(1 << n):
                    fixed = assignment(n, bits)
                    for j, indicator in enumerate(rhs, start=1):
                        wanted = bits.bit_count() >= j
                        assert solver.solve(assumptions=fixed + [indicator if wanted else -indicator])
                        assert not solver.solve(assumptions=fixed + [-indicator if wanted else indicator])
                        checks += 2
    return checks


def profiles() -> tuple[int, int]:
    checks = positive = 0
    for n in range(5, 10):
        high = list(range(n - 3, n))
        low = [1, 2, 3]
        forbidden = [(k, h, ell) for k in range(n) for h in range(3)
                     for ell in range(3) if (k + 2 * h + ell) % 3 == 0]
        cnf = module.encode(n, 0, n)
        restrict_profiles(cnf, n, high, low, 2, forbidden, n, 3)
        blocked = set(forbidden)
        with Solver(name="cadical195", bootstrap_with=cnf.clauses) as solver:
            for bits in range(1 << n):
                selected = {i for i in range(1, n + 1) if bits & (1 << (i - 1))}
                k = len(selected)
                h = len(selected.intersection(high))
                ell = len(selected.intersection(low))
                expected = valid(n, selected, 0, n) and h <= 2 and (k, h, ell) not in blocked
                actual = solver.solve(assumptions=assignment(n, bits))
                assert actual == expected, (n, bits, k, h, ell, expected, actual)
                checks += 1
                positive += expected
    return checks, positive


if __name__ == "__main__":
    count = counters()
    profiles_count, positives = profiles()
    print(f"exact-counter checks: {count}")
    print(f"profile checks: {profiles_count}, positive: {positives}")
