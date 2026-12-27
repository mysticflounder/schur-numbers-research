"""Bound the number of unresolved cases a fixed non-five-colourable subset can cover."""

import sys
from itertools import combinations, product

from screen import self_test, solve, valid
from verify import DOMAIN, HERE, census


def analyse():
    words = dict(enumerate(census(), 1))
    remaining = {
        i: a
        for i, a in words.items()
        if all(not a.isdisjoint(range(d, 162 * d, d)) for d in range(1, 4))
    }
    assert len(remaining) == 86

    def shared(ids):
        return DOMAIN - set.union(*(remaining[i] for i in ids))

    def multiples(m):
        return range(m, 547, m)

    residues = {
        int(m): s
        for m, s in (
            line.split() for line in (HERE / "residues.txt").read_text().splitlines()
        )
    }
    for m, word in residues.items():
        assert len(word) == m - 1 and set(word) <= set("01234")
        assert valid({x: word[x % m - 1] for x in DOMAIN if x % m})

    first = frozenset(range(6, 40))
    second = frozenset(range(42, 68))
    for i in first:
        split = i + 29
        assert remaining[i] == {
            x for x in DOMAIN if x % 8 in ((2, 3) if x <= 8 * split else (1, 2))
        }
    common = shared(first)
    assert len(common) == 375 and common == shared([6, 39])
    assert len(shared(second)) == 206 and shared(second).isdisjoint(multiples(149))
    print(
        "IDs 6–39 share 375 sites. IDs 42–67 share 206 sites, five-coloured modulo 149."
    )

    # Any non-five-colourable subset must contain a multiple of each modulus.
    moduli = (129, 137, 139, 147)
    assert set(moduli) | {149} <= residues.keys()
    possible = set()
    for choice in product(*(multiples(m) for m in moduli)):
        ids = frozenset(i for i, a in remaining.items() if a.isdisjoint(choice))
        if len(ids) >= 34:
            possible.add(ids)
    pool = first | {97}
    assert pool in possible and all(ids <= pool for ids in possible)
    # Exclude every 34-subset of the pool containing ID 97 using one witness.
    sites = shared([7, 38, 97])
    word = (HERE / "shared-266.txt").read_text().strip()
    assert len(word) == len(sites) == 266 and set(word) <= set("01234")
    assert valid(dict(zip(sorted(sites), word, strict=True)))
    assert all(shared(pool - {i}) <= sites for i in first)
    print("Only IDs 6–39 remain possible as a group of 34. No larger group survives.")

    separate = [23, 43, 53, 72, 90, 127, 128, 139]
    for i, j in combinations(separate, 2):
        assert any(shared([i, j]).isdisjoint(multiples(m)) for m in residues)
    print(
        "All 28 pairwise intersections of these eight complements are five-colourable:",
        separate,
    )
    return common


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    common = analyse()
    if sys.argv[1:] == ["--solve"]:
        self_test("cadical")
        print("375-site intersection", solve(common, 5, 300000, "cadical"))
    elif sys.argv[1:]:
        raise SystemExit("Usage: shared.py [--solve]")
