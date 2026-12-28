"""Replay the joint extension examples and the seven pair deletions."""

import csv
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

from intersection import HERE, domain

D = domain()
E = [x for x in D if x not in (8, 16)]
COLOURS = range(5)


def decode(sites, digits):
    assert set(digits) <= set("01234")
    return dict(zip(sites, map(int, digits), strict=True))


def violations(w):
    return [
        (x, y, x + y)
        for x, y in combinations_with_replacement(sorted(w), 2)
        if w[x] == w[y] == w.get(x + y)
    ]


def check(w, a, b):
    assert sorted(w) == E and not violations(w)
    for hole, expected in [(8, a), (16, b)]:
        choices = {c for c in COLOURS if not violations(w | {hole: c})}
        assert choices == expected
    assert not any(i != j for i in a for j in b)


def insertion_cost(sites, hole):
    """Certify a minimum deletion count by matching lower and upper bounds."""
    left = set(sites)
    blocks = []
    deleted = set()
    while left:
        y = max(left)
        left.remove(y)
        if y == 2 * hole or 2 * y == hole:
            blocks.append({y})
            deleted.add(y)
        elif abs(y - hole) in left:
            z = abs(y - hole)
            left.remove(z)
            blocks.append({y, z})
            deleted.add(z)
    assert len(set().union(*blocks)) == sum(map(len, blocks))
    assert all(violations(dict.fromkeys(block | {hole}, 0)) for block in blocks)
    assert len(deleted) == len(blocks)
    assert not violations(dict.fromkeys((sites - deleted) | {hole}, 0))
    return len(blocks)


def check_costs(w, k, expected):
    classes = [{x for x in E if w[x] == c} for c in COLOURS]
    a, b = [[insertion_cost(s, hole) for s in classes] for hole in (8, 16)]
    assert (a, b) == expected
    assert w[8] == w[16] == k
    return min(a[i] + b[j] for i, j in permutations(COLOURS, 2) if k not in (i, j))


def check_dilations():
    with (HERE / "results.tsv").open() as f:
        remaining = {
            int(row["id"])
            for row in csv.DictReader(f, delimiter="\t")
            if row["status"] == "UNKNOWN"
        }
    with (HERE / "sets.tsv").open() as f:
        terminals = {
            int(row["id"]): set(map(int, row["sites"].split(",")))
            for row in csv.DictReader(f, delimiter="\t")
        }
    counts = Counter(
        tuple(
            d
            for d in range(1, 546 // 136 + 1)
            if all(i * d not in terminals[index] for i in range(1, 137))
        )
        for index in remaining
    )
    assert counts == {(4,): 37, (2,): 13, (): 36}
    print("Dilation steps in the 86 unresolved complements", counts)


def main():
    assert len(E) == 373
    words = []
    for name, k in [("near-375", 2), ("near-24140", 4)]:
        w = decode(D, (HERE / f"{name}.txt").read_text().strip())
        assert violations(w) == [(8, 8, 16), (8, 16, 24)]
        words.append(w)
        check({x: w[x] for x in E}, {k}, {k})
    old, new = words
    assert check_costs(old, 2, ([20, 31, 0, 37, 77], [19, 31, 0, 35, 77])) == 50
    assert check_costs(new, 4, ([37, 30, 41, 29, 0], [35, 27, 42, 30, 0])) == 56
    distance = min(sum(old[x] != p[new[x]] for x in D) for p in permutations(COLOURS))
    assert distance == 101

    w = {x: old[x] for x in E}
    check(w | {4: 2}, set(), {2})
    check(w | {137: 2}, {2}, set())
    check(w | {137: 2, 145: 2}, set(), set())
    check(decode(E, (HERE / "three8.txt").read_text().strip()), {0, 1, 4}, set())
    print(
        "Six proper 373-site examples checked. Minimum renamed distance on D", distance
    )

    expected = [
        [(16, 16, 32), (16, 32, 48), (16, 48, 64), (32, 32, 64)],
        [(16, 16, 32), (16, 32, 48), (64, 64, 128)],
        [(24, 24, 48), (24, 48, 72), (24, 72, 96), (48, 48, 96)],
    ]
    required = {8, 16, 137, 145, 161, 278, 294, 310}
    pairs = set()
    for row, bad in zip(
        (HERE / "pinned.txt").read_text().splitlines(), expected, strict=True
    ):
        w = decode(D, row)
        assert (w[8], w[16]) == (0, 1) and violations(w) == bad
        endpoints = set().union(*bad) - required
        for pair in combinations(sorted(endpoints), 2):
            if all(set(pair).intersection(edge) for edge in bad):
                assert not violations({x: w[x] for x in D if x not in pair})
                pairs.add(pair)
    assert pairs == {
        (32, 48),
        (32, 64),
        (32, 128),
        (24, 48),
        (24, 96),
        (48, 72),
        (48, 96),
    }
    print("Seven pair deletions checked", sorted(pairs))
    check_dilations()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
