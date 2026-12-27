"""Check the near-colouring, its repair bound and the signed progression test."""

import csv
import re
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
COLOURS = "01234"


def domain():
    with (HERE / "sets.tsv").open() as f:
        rows = {
            int(r["id"]): set(map(int, r["sites"].split(",")))
            for r in csv.DictReader(f, delimiter="\t")
        }
    sites = set(range(1, 547)) - set.union(*(rows[i] for i in range(6, 40)))
    assert len(sites) == 375
    assert sites == {
        x
        for x in range(1, 545)
        if x % 8 in {0, 4, 5, 6, 7} or (x % 8 == 1 and x <= 280)
    }
    return sorted(sites)


def check_word(sites):
    text = (HERE / "near-375.txt").read_text().strip()
    assert set(text) == set(COLOURS)
    word = dict(zip(sites, text, strict=True))
    edges = [
        (x, y, x + y)
        for x, y in combinations_with_replacement(sites, 2)
        if x + y in word
    ]
    assert len(edges) == 26656
    bad = [(x, y, z) for x, y, z in edges if word[x] == word[y] == word[z]]
    assert bad == [(8, 8, 16), (8, 16, 24)]
    for hole in (8, 16):
        reduced = {x: a for x, a in word.items() if x != hole}
        assert len(reduced) == 374
        assert all(
            reduced.get(x + y) != c
            for x, c in reduced.items()
            for y, b in reduced.items()
            if b == c
        )
    print("Verified 26,656 triples and both 374-site colourings. Violations:", bad)
    return word, edges, bad


def check_lean_data(word):
    """Tie the embedded Lean numerals to the independently checked text files."""
    lean = HERE.parents[1] / "lean" / "ClassicalSchur"
    source = (lean / "Rule90Base.lean").read_text()
    match = re.search(r"def nearPacked : ℕ := (0x[0-9a-fA-F]+)", source)
    assert match and int(match[1], 16) == sum(
        int(c) << (3 * x) for x, c in word.items()
    )
    source = (lean / "Rule90DeletionModular.lean").read_text()
    rows = re.findall(r'private def masks(\d+) := tile (\d+)\s+"([0-4]+)"', source)
    assert len(rows) == 6
    assert {int(x) for x, _, _ in rows} == {137, 145, 161, 278, 294, 310}
    residues = dict(
        line.split() for line in (HERE / "residues.txt").read_text().splitlines()
    )
    for x, m, digits in rows:
        assert digits == residues[m]
        assert [i for i in word if i % int(m) == 0] == [int(x)]
    print("Lean inputs match the 375-digit word and all six residue words.")


def modular_deletions(sites):
    residues = dict(
        line.split() for line in (HERE / "residues.txt").read_text().splitlines()
    )
    holes = set()
    for m in (137, 139, 145, 147, 155, 161):
        text = residues[str(m)]
        assert len(text) == m - 1 and set(text) <= set(COLOURS)
        word = {x: text[x % m - 1] for x in sites if x % m}
        assert len(word) == 374
        assert all(
            word.get(x + y) != c
            for x, c in word.items()
            for y, b in word.items()
            if b == c
        )
        holes.update(set(sites) - word.keys())
    assert holes == {137, 145, 161, 278, 294, 310}
    print("Verified single-site deletions from residue words:", sorted(holes))


def exclude_repairs(word, edges, bad, limit):
    """Record the still-unfixed support of each current monochromatic triple."""
    incident = {x: [] for x in word}
    for triple in edges:
        support = sorted(set(triple))
        for x in support:
            incident[x].append(tuple(y for y in support if y != x))

    # Ordering heuristic only. Prefer sites difficult to move in the original word.
    score = {
        x: min(
            sum(all(word[y] == c for y in s) for s in incident[x])
            for c in COLOURS
            if c != word[x]
        )
        for x in word
    }
    nodes = 0

    def visit(fixed, pending):
        nonlocal nodes
        nodes += 1
        if len(fixed) > limit:
            return
        if not pending:
            raise ValueError(f"Found a repair: {fixed}")

        # Each disjoint support needs a different additional change.
        counts = Counter(x for e in pending for x in e)
        used = set()
        remaining = limit - len(fixed)
        for e in sorted(pending, key=lambda e: (len(e), sum(counts[x] for x in e))):
            if used.isdisjoint(e):
                remaining -= 1
                if remaining < 0:
                    return
                used.update(e)

        split = min(pending, key=lambda e: (len(e), -sum(score[x] for x in e)))
        assert split
        for x in split:
            unchanged = [s for s in pending if x not in s]
            for c in COLOURS:
                if c == word[x]:
                    continue
                new = []
                for rest in incident[x]:
                    if all(fixed.get(y, word[y]) == c for y in rest):
                        free = tuple(y for y in rest if y not in fixed)
                        if not free:
                            break  # A complete monochromatic support is fixed.
                        new.append(free)
                else:
                    visit({**fixed, x: c}, unchanged + new)

    visit({}, [tuple(sorted(set(e))) for e in bad])
    return nodes


def patterns(red, blue):
    # A red pivot would force its two neighbours blue at a forbidden blue distance.
    # For two pivots distance blue apart, one of all six entries must use another colour.
    offsets = {s * d for d in red for s in (-1, 1)}
    pairs = {(a, b) for a in offsets for b in offsets if b - a == blue}
    for (a, b), (c, d) in product(pairs, repeat=2):
        support = {0, a, b, blue, blue + c, blue + d}
        yield {i - min(support) for i in support}


def pack(n, pattern):
    used = set()
    count = 0
    for shift in range(n - max(pattern)):
        points = {shift + x for x in pattern}
        if points.isdisjoint(used):
            used.update(points)
            count += 1
    return count


def bounds(n):
    for z in range(2, 46):
        for x in range(1, z):
            y = z - x
            for red, blue in [({x, y}, z), ({x, z}, y)]:
                if blue not in red:
                    yield max(pack(n, p) for p in patterns(red, blue))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    points = domain()
    colours, triples, violations = check_word(points)
    check_lean_data(colours)
    modular_deletions(points)
    signed = [abs(8 * i + 1) for i in range(-68, 35)]
    assert len(set(signed)) == 103 and set(signed) <= set(points)
    assert set(range(8, 361, 8)) <= set(points)
    cases = list(bounds(len(signed)))
    assert len(cases) == 1958 and min(cases) == 8
    print("Checked 1,958 triangle cases. Minimum disjoint translates:", min(cases))
    visited = exclude_repairs(colours, triples, violations, 45)
    print("No repair within 45 changes. Search nodes:", visited)
