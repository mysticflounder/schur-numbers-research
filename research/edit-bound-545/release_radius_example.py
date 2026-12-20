#!/usr/bin/env python3
"""Check a fixed-label radius counterexample to maximal-transfer forcing."""

from itertools import combinations, product

SEED = (0, 1, 2, 2, 1, 0)
PALETTE = range(3)
RELEASED = {0, 1}
SITES = tuple(i for i, colour in enumerate(SEED, 1) if colour in RELEASED)


def proper(word):
    return all(
        not (word[x - 1] == word[y - 1] == word[x + y - 1])
        for x in range(1, len(word) + 1)
        for y in range(x, len(word) - x + 1)
    )


def powerset(items):
    return (frozenset(c) for n in range(len(items) + 1) for c in combinations(items, n))


def main():
    assert proper(SEED)
    assert SITES == (1, 2, 5, 6)

    # Test every possible crossing set, holding non-crossing sites at the seed.
    feasible = []
    for transfer in powerset(SITES):
        word = list(SEED)
        for i in transfer:
            word[i - 1] = 2
        if proper(word):
            feasible.append(transfer)
    maximal = [a for a in feasible if not any(a < b for b in feasible)]
    assert maximal == [frozenset({5})], maximal

    # All 3^4 assignments to the released sites, fixed endpoint colour 0.
    repairs = []
    for assignment in product(PALETTE, repeat=len(SITES)):
        word = list(SEED)
        for i, colour in zip(SITES, assignment):
            word[i - 1] = colour
        word.append(0)
        if proper(word):
            edits = sum(a != b for a, b in zip(word[:6], SEED))
            repairs.append((tuple(word), edits))
    expected = {
        ((0, 1, 2, 2, 0, 1, 0), 2),
        ((0, 1, 2, 2, 1, 1, 0), 1),
        ((0, 1, 2, 2, 2, 1, 0), 2),
        ((1, 0, 2, 2, 1, 0, 0), 2),
        ((1, 0, 2, 2, 2, 0, 0), 3),
        ((1, 0, 2, 2, 2, 1, 0), 4),
    }
    assert set(repairs) == expected, repairs
    assert min(edits for _, edits in repairs) == 1
    assert min(edits for word, edits in repairs if word[4] == 2) == 2
    print("81 assignments; 6 repairs; unique maximal transfer {5}")
    print("minimum old-site edits: unrestricted 1; forced crossing 2")


if __name__ == "__main__":
    main()
