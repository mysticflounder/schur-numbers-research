"""Replay the modular-sum counterexamples using the public locked patterns."""

from csv import DictReader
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
    require(seen == EXPECTED, f"missing patterns {EXPECTED - seen}")


if __name__ == "__main__":
    main()
