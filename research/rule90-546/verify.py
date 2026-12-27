"""Replay the Rule 90 witnesses and check the recorded sets and screening decisions."""

import csv
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
N = 546
DOMAIN = set(range(1, N + 1))


def edge(s):
    return any(x + y in s for x in s for y in s)


def replay(b, u, v):
    """Evolve a unary seed in coordinates moving one cell left per step."""
    assert 0 <= b < 1024 and u != v
    state = (1 << (2 * abs(u - v))) - 1
    for _ in range(1024 + b + 1):
        state ^= state << 2
    start = 2 * max(u, v)
    state = state >> start if start >= 0 else state << (-start)
    return {i for i in DOMAIN if state >> (2 * (i - 1)) & 1}


def census():
    with (HERE / "sets.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    with (HERE / "results.tsv").open() as f:
        results = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == len(results) == 143
    words = []
    counts = Counter()
    for i, (row, result) in enumerate(zip(rows, results), 1):
        a = set(map(int, row["sites"].split(",")))
        assert row["sites"] == ",".join(map(str, sorted(a)))
        assert row["id"] == result["id"] == str(i)
        assert row["size"] == result["size"] == str(len(a))
        assert N in a and a <= DOMAIN and not edge(a)
        assert a == replay(*(int(row[key]) for key in ("b", "start1", "start0")))
        # Test every attempted addition with the new site as sum or summand.
        for j in DOMAIN - a:
            assert 2 * j in a or any(j - x in a or j + x in a for x in a)
        ds = tuple(
            d for d in range(1, N // 161 + 1) if a.isdisjoint(range(d, 162 * d, d))
        )
        counts[ds] += 1
        assert result["d"] == (str(ds[0]) if ds else "-")
        assert result["status"] == ("S5" if ds else "UNKNOWN")
        assert result["model"] == "-"
        words.append(a)
    keys = [(len(a), sum(1 << x for x in a)) for a in words]
    assert keys == sorted(set(keys))
    assert (keys[0][0], keys[-1][0]) == (114, 273)
    assert counts == Counter({(1,): 1, (2,): 56, (): 86})
    print(
        "143 direct Rule 90 replays, sizes 114 to 273. Dilation hits in complements:",
        counts,
    )
    return words


def completions(x, y):
    assert x != 2 * y and y != 2 * x
    return {x + y, abs(x - y), 2 * x, 2 * y, Fraction(x, 2), Fraction(y, 2)} - {0}


def pullback():
    s = completions(1, 4)
    pairs = [(c, e) for c, e in product(s, repeat=2) if edge({2, c, e})]
    assert set(pairs) == {(3, 5), (5, 3)}
    assert [
        (a, c, e, h)
        for a in (1, 4)
        for c, e in pairs
        for h in completions(c, c)
        if edge({a, e, h})
    ] == [(1, 3, 5, 6)]
    for k in (7, 8, 9):
        assert set.intersection(
            *(completions(i, k - i) for i in range(1, k // 2 + 1) if 3 * i != k)
        ) == {k}
    print("Checked finite cases of the dilation argument.")


def coverage(words):
    k = {149, 296, 322}
    base = {148, 161, 298, 444, 447, 483, 546}
    assert not edge(base) and all(edge(base | {x}) for x in k)
    assert all(a & k for a in words)
    residues = dict(
        line.split() for line in (HERE / "residues.txt").read_text().splitlines()
    )
    assert set(map(int, residues)) == {129, 137, 139, 145, 147, 148, 149, 155, 161}
    for key, word in residues.items():
        m = int(key)
        assert len(word) == m - 1 and set(word) <= set("01234")
        colours = dict(enumerate(word, 1))
        assert all(
            colours.get((i + j) % m) != c
            for i, c in colours.items()
            for j, y in colours.items()
            if c == y
        )
    for m, x in [(148, 296), (149, 149), (161, 322)]:
        assert set(range(m, N + 1, m)) <= base | {x}
    print("All nine modular witnesses pass.")
    count_extensions(base)
    print(
        "Intersections with K:",
        Counter(tuple(sorted(a & k)) for a in words),
    )


def count_extensions(base):
    vertices = {x for x in range(274, N + 1) if x not in base and not edge(base | {x})}
    assert len(vertices) == 257
    neighbours = {x: {y for y in vertices if abs(y - x) in base} for x in vertices}
    assert all(len(adj) <= 2 for adj in neighbours.values())
    sizes = []
    while vertices:
        start = next(x for x in vertices if len(neighbours[x]) < 2)
        stack = [start]
        size = 0
        while stack:
            x = stack.pop()
            vertices.remove(x)
            size += 1
            stack.extend(neighbours[x] & vertices)
        sizes.append(size)
    counts = [1, 1, 2]
    for _ in range(3, max(sizes) + 1):
        counts.append(counts[-2] + counts[-3])
    lower = prod(counts[n] for n in sizes)
    assert lower == 7784848633463767695985312500
    print("Path sizes:", Counter(sizes), "maximal independent sets:", lower)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    coverage(census())
    pullback()
