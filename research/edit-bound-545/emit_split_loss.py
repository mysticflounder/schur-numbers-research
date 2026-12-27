"""Partition loss candidates and emit the kernel-checked SplitLossData certificate."""

import argparse
import ast
from itertools import combinations, product
from pathlib import Path

LEAN = Path(__file__).resolve().parents[2] / "lean" / "ClassicalSchur"
OUTPUT = LEAN / "SplitLossData.lean"


def inputs(k):
    source = (LEAN / f"ModularModel545Row{k:02}.lean").read_text()

    def read_list(name):
        body = source.split(f"def {name} : List ", 1)[1].split(":=", 1)[1]
        return ast.literal_eval(body.split("]", 1)[0] + "]")

    masks = read_list("narrow")
    domains = {
        i: {c for c, mask in enumerate(masks) if (mask >> i) & 1} for i in range(1, 546)
    }
    events = []
    for x, y, c in read_list("keep"):
        z = x + y - 546
        common = domains[z] & domains[546 - z]
        if c in common:
            for d in sorted(domains[x] & domains[y]):
                for e in sorted(common - {d}):
                    events.append((x, y, c, d, e))
    return domains, events


def consistent(domains, literals):
    if len(dict(literals)) != len(literals):
        return False
    for (i, a), (j, b) in product(literals, repeat=2):
        if a != b:
            continue
        if (
            (i + j, a) in literals
            or domains.get(i + j) == {a}
            or domains.get(i - j) == {a}
        ):
            return False
    return True


def possible(domains, events):
    """Test necessary conditions only. Lean checks the certificate independently."""
    before, after = set(), set()
    for x, y, c, d, e in events:
        z = x + y - 546
        before.update((i, c) for i in (x, y, z, 546 - z))
        after.update(((x, d), (y, d), (z, e), (546 - z, e)))
    if not consistent(domains, before) or not consistent(domains, after):
        return False

    def fits(a, b):
        return all((a == c) == (b == d) for _, _, c, d, _ in events)

    def mirrors_fit(h, g):
        for x, y, c, d, _ in events:
            for i in (x, y):
                if not any(
                    a != c and b != d and (a == h) == (b == g) and fits(a, b)
                    for a, b in product(domains[546 - i], repeat=2)
                ):
                    return False
        return True

    return (
        all(fits(c, d) for _, _, c, d, _ in events)
        and any(fits(a, b) for a, b in product(domains[182], repeat=2))
        and any(
            fits(h, g) and mirrors_fit(h, g) for h, g in product(domains[364], repeat=2)
        )
    )


def partition(k):
    domains, events = inputs(k)
    candidates = [t for t in events if possible(domains, [t])]
    free = set(range(len(candidates)))
    adjacent = [set() for _ in candidates]
    for i, j in combinations(sorted(free), 2):
        t, u = candidates[i], candidates[j]
        if t[:2] != u[:2] and possible(domains, [t, u]):
            adjacent[i].add(j)
            adjacent[j].add(i)
    assigned = {}

    def forbidden(i):
        return {assigned[j] for j in adjacent[i] if j in assigned}

    def search():
        if not free:
            return True
        i = max(free, key=lambda j: (len(forbidden(j)), len(adjacent[j]), -j))
        free.remove(i)
        # Empty bins are interchangeable, so try at most one new bin.
        limit = min(6, max(assigned.values(), default=-1) + 2)
        for b in sorted(set(range(limit)) - forbidden(i)):
            assigned[i] = b
            if search():
                return True
            del assigned[i]
        free.add(i)
        return False

    if not search():
        raise ValueError(f"No six-bin certificate for pattern {k}")
    groups = [[] for _ in range(max(assigned.values(), default=-1) + 1)]
    for i, event in enumerate(candidates):
        groups[assigned[i]].append("⟨" + ",".join(map(str, event)) + "⟩")
    return groups


HEADER = """/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SplitLossBins
import ClassicalSchur.ModularFamilies545

/-! Each tuple records x, y, the original colour, the new summand colour
and the new output colour. Every inner list contributes at most one pair.
The kernel checks coverage and all within-bin exclusions against the
original catalogue, so no assumption about the search is needed. -/

namespace ClassicalSchur.SplitLoss
open Locked545.ModularModel

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
"""


def row(k):
    groups = partition(k)
    data = ",\n  ".join("[" + ", ".join(g) + "]" for g in groups)
    return f"""
private def bins{k} : Bins := [
  {data}]

private theorem check{k} : checked Row{k}.narrow Row{k}.keep bins{k} = true := by
  decide +kernel
"""


def render():
    branches = "".join(f"  · exact ⟨bins{k}, check{k}⟩\n" for k in range(1, 24))
    return (
        HEADER
        + "".join(map(row, range(1, 24)))
        + """
theorem covered (k : Fin 23) :
    ∃ bs, checked (catalogue k).masks (catalogue k).sums bs = true := by
  fin_cases k
"""
        + branches
        + """
end ClassicalSchur.SplitLoss
"""
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        if OUTPUT.read_text() != render():
            raise SystemExit(f"Certificate differs from {OUTPUT}")
        print("Matched all 23 partitions.")
    else:
        OUTPUT.write_text(render())
