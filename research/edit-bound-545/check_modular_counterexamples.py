"""Replay the modular-sum counterexamples using the public locked patterns."""

from csv import DictReader
from itertools import product
from math import gcd
from pathlib import Path

from three_source import patterns, require


M = 546
DATA = Path(__file__).with_name("modular-counterexamples.tsv")
EXPECTED = {1, 2, 3, 4, 5, 8, 9, 10, 13, 17, 19}


def check_word(word, core):
    require(len(word) == M - 1 and set(word) == set("123456"), "bad word")
    # The TSV uses 1..6, while LockedData545 uses 0..5 with wildcard 6.
    colours = [None] + [int(digit) - 1 for digit in word]
    require(all(pin == 6 or pin == colours[i] for i, pin in enumerate(core, 1)),
            "word disagrees with a fixed site")
    splits = [p for p in range(1, M // 2) if colours[p] != colours[M - p]]
    sums = []
    for x in range(1, M):
        for y in range(x, M):
            z = (x + y) % M
            if z and colours[x] == colours[y] == colours[z]:
                require(x + y > M, f"ordinary sum {x} + {y} = {z}")
                sums.append((x, y, z))
    return splits, sums


def check_neighbours(word, core, splits, sums):
    # Each edit starts from the same pattern 5 witness.
    for site, colour, remaining in [(528, "1", [61, 182, 191]), (485, "5", splits)]:
        require(word[site - 1] == "2", f"unexpected colour at {site}")
        edited = word[:site - 1] + colour + word[site:]
        new_splits, new_sums = check_word(edited, core)
        require(new_splits == remaining, f"unexpected splits after editing {site}")
        require(new_sums == [t for t in sums if site not in t],
                f"unexpected sums after editing {site}")
        print(f"  site {site} to {colour}: s = {len(new_splits)}, b = {len(new_sums)}")


def check_variation(word, core):
    edits = [((528,), "3"), ((485,), "5"), ((121, 425), "3"),
             ((294, 252), "3"), ((467, 79), "3")]
    units = [i for i in range(1, M) if gcd(i, M) == 1]
    signatures = {}
    for bits in product((0, 1), repeat=5):
        edited = list(word)
        for keep, (sites, replacement) in zip(bits, edits, strict=True):
            for site in sites:
                require(word[site - 1] == "2", f"unexpected colour at {site}")
                if not keep:
                    edited[site - 1] = replacement
        splits, sums = check_word("".join(edited), core)
        require(splits == [18, 61, 182, 191], f"unexpected splits for {bits}")
        a, d, u, v, t = bits
        rules = [(1, 191, 364), (1, 355, 355), (a, 182, 528), (a, 355, 528),
                 (d, 485, 485), (d*u, 182, 485), (d*v, 355, 485), (a*d*t, 485, 528)]
        expected = {(x, y, x + y - M) for active, x, y in rules if active}
        require(set(sums) == expected, f"unexpected sums for {bits}")
        # Multiplication permutes modular triples. Every monochromatic one
        # must still wrap after multiplying the sites by the inverse unit.
        count = sum(all((i*x) % M + (i*y) % M > M for x, y, _ in sums) for i in units)
        require(count == (12 if not d else 8 if not u else 5), f"unit count for {bits}")
        signatures[tuple(sums)] = count
    require(len(signatures) == 14, "expected 14 distinct sets of sums")
    for b in range(2, 9):
        counts = [n for sums, n in signatures.items() if len(sums) == b]
        print(f"  b = {b}: {len(counts)} sets, proper unit counts {sorted(set(counts))}")


def main():
    cores = {k: core for k, core, _ in patterns()}
    seen = set()
    with DATA.open(newline="") as file:
        for row in DictReader(file, delimiter="\t"):
            k = int(row["pattern"])
            require(k in EXPECTED - seen, f"unexpected or duplicate pattern {k}")
            seen.add(k)
            splits, sums = check_word(row["word"], cores[k])
            s, b = len(splits), len(sums)
            require(s == int(row["splits"]) and b == int(row["modular_sums"]),
                    f"incorrect counts for pattern {k}")
            require(b > 2 * s - 1, f"no violation for pattern {k}")
            print(f"pattern {k:2}: s = {s:2}, b = {b:2}, 2s - 1 = {2*s-1:2}")
            if k == 5:
                print("split representatives", splits)
                print("modular sums", sums)
                check_neighbours(row["word"], cores[k], splits, sums)
                check_variation(row["word"], cores[k])
    require(seen == EXPECTED, f"missing patterns {EXPECTED - seen}")


if __name__ == "__main__":
    main()
