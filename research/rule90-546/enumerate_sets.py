"""Enumerate unary-block Rule 90 maximal sum-free sets containing the endpoint."""

from argparse import ArgumentParser
from pathlib import Path


def maximal(word, n):
    """Bits 1..n. A new site is blocked by a sum, a difference, or its double."""
    sums = diffs = halves = 0
    rest = word
    while rest:
        low = rest & -rest
        i = low.bit_length() - 1
        if word & (word >> i):
            return False
        sums |= word << i
        diffs |= word >> i
        if i % 2 == 0:
            halves |= 1 << (i // 2)
        rest ^= low
    return ((word | sums | diffs | halves) >> 1) & ((1 << n) - 1) == (1 << n) - 1


def enumerate_sets(n):
    p = 1 << (n - 1).bit_length()
    mask = (1 << n) - 1
    words = {}
    count = 0
    row = 1 | (1 << p)
    for b in range(p):
        # Row P_(p+b), padded on both sides. Keep a window start for each distinct word.
        windows = {}
        padded = row << n
        for pos in range(n + p + b + 1):
            windows[padded & mask] = pos - n
            padded >>= 1
        off, on = [], []
        for w in windows:
            (on if w >> (n - 1) else off).append(w)
        count += len(on) * len(off)
        for a in on:
            for c in off:
                w = (a ^ c) << 1
                if w & (w >> ((w & -w).bit_length() - 1)):
                    continue
                if w not in words and maximal(w, n):
                    words[w] = (b, windows[a], windows[c])
        row ^= row << 1
    return words, count


def sites(word, n):
    return [i for i in range(1, n + 1) if (word >> i) & 1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    words, count = enumerate_sets(args.n)
    with args.out.open("w") as out:
        print("id\tb\tstart1\tstart0\tsize\tsites", file=out)
        for idx, w in enumerate(sorted(words, key=lambda w: (w.bit_count(), w)), 1):
            print(
                idx,
                *words[w],
                w.bit_count(),
                ",".join(map(str, sites(w, args.n))),
                sep="\t",
                file=out,
            )
    sizes = [w.bit_count() for w in words]
    print(args.n, count, len(words), min(sizes), max(sizes))
