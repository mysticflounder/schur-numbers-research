"""Check the split-endpoint bounds for 545 sites. Only uses the standard library."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import DictReader
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

from check_modular_counterexamples import check_word
from modular_families import M, OLD, model, patterns, require, satisfiable


HERE = Path(__file__).resolve().parent
COLOURS = range(1, 7)


def endpoint_options(domains, clauses):
    """At each label retain ordered split colours, or None for any match."""
    options = {}
    for p in range(1, M // 2):
        q = M - p
        pairs = set()
        for a, b in product(domains[p], domains[q]):
            if satisfiable(domains, clauses, [(p, a), (q, b)]):
                pairs.add(None if a == b else (a, b))
        require(pairs, f"empty domain at label {p}")
        options[p] = pairs
    return options


def alignments(left, right):
    """Necessary condition at every label forced to split on either side."""
    forced = [p for p in left if None not in left[p] or None not in right[p]]
    if any(left[p] == {None} or right[p] == {None} for p in forced):
        return
    for perm in permutations(COLOURS):
        rename = (0,) + perm
        if all(any((rename[a], rename[b]) in right[p] for a, b in left[p] - {None})
               for p in forced):
            yield rename


def distinguish_families(data):
    for i, j in combinations(data, 2):
        domains, clauses, left = data[i]
        right = data[j][2]
        if not any(alignments(left, right)):
            continue
        # An equal split set can only use sites where both patterns allow a split.
        extra = [((p, a), (M - p, b)) for p in left if right[p] == {None}
                 for a, b in left[p] - {None}]
        require(not satisfiable(domains, clauses + extra, []),
                f"cannot separate patterns {i} and {j}")


def check_losses(domains, clauses, wraps, options, pattern):
    """Exclude seven distinct modular sums present in the first word only.

    A lost sum forces both summand colours on both sides. Its result must
    be in a matched pair (possibly the midpoint) in each word. Relax all
    other requirements on the two words, so rejection is sufficient.
    """
    @cache
    def alternatives(x, y, z, colour, renamed):
        targets = domains[z] & domains[M - z]
        first = frozenset((i, colour) for i in (x, y, z, M - z))
        if colour not in targets or not satisfiable(domains, clauses, first):
            return ()
        choices = []
        for other in sorted(targets - {renamed}):
            second = frozenset(((x, renamed), (y, renamed), (z, other), (M - z, other)))
            if satisfiable(domains, clauses, second):
                choices.append((first, second))
        return tuple(choices)

    def possible(groups, need, first, second):
        if need == 0:
            return True
        for index, group in enumerate(groups):
            if len(groups) - index < need:
                break
            for left, right in group:
                if (satisfiable(domains, clauses, first | left)
                        and satisfiable(domains, clauses, second | right)
                        and possible(groups[index + 1:], need - 1, first | left, second | right)):
                    return True
        return False

    seen = set()
    for rename in alignments(options, options):
        # Only summands whose entire split pair can match under this
        # renaming can witness a loss. A midpoint is never a summand.
        allowed = set()
        for p, pairs in options.items():
            for a, b in pairs - {None}:
                if (rename[a], rename[b]) in pairs:
                    allowed.update(((p, a), (M - p, b)))
        by_pair = defaultdict(list)
        for _, c, (x, y, z) in wraps:
            if (x, c) in allowed and (y, c) in allowed:
                choices = alternatives(x, y, z, c, rename[c])
                if choices:
                    by_pair[x, y].extend(choices)
        groups = tuple(tuple(g) for g in by_pair.values())
        if groups in seen:
            continue
        seen.add(groups)
        require(not possible(groups, 7, frozenset(), frozenset()),
                f"seven losses not excluded for pattern {pattern}, map {rename}")


def check_examples(cores):
    with (HERE / "split-endpoints.tsv").open(newline="") as file:
        witnesses = list(DictReader(file, delimiter="\t"))
    rows = {int(row["pattern"]): row for row in witnesses}
    require(len(witnesses) == 3 and set(rows) == {1, 2, 9}, "unexpected witness rows")
    checked = {}
    for pattern, row in rows.items():
        labels, sums = check_word(row["word"], cores[pattern])
        require((len(labels), len(sums)) == (int(row["splits"]), int(row["modular_sums"])),
                f"bad counts in example {pattern}")
        checked[pattern] = labels, set(sums)
    require(checked[1][0] == checked[2][0] and len(checked[1][0]) == 20
            and [len(checked[i][1]) for i in (1, 2)] == [6, 31], "label example")

    labels, original = checked[9]
    word = rows[9]["word"]
    edits = [(61, "3", 513, 518), (79, "5", 182, 443), (139, "5", 443, 510),
             (175, "3", 404, 513), (205, "5", 443, 444), (210, "5", 313, 443)]
    require(len(labels) == 8 and len(original) == 7, "pattern 9 start")
    for flags in product((False, True), repeat=len(edits)):
        edited = list(word)
        expected = original.copy()
        for apply, (p, c, x, y) in zip(flags, edits, strict=True):
            require(p not in labels, f"changed split at {p}")
            if apply:
                edited[p - 1] = edited[M - p - 1] = c
                expected.add((x, y, x + y - M))
        new_labels, sums = check_word("".join(edited), cores[9])
        require(new_labels == labels and expected == set(sums)
                and len(sums) == 7 + sum(flags), f"pattern 9 switches {flags}")


def check_seven_colours():
    base = (HERE.parent / "all-545-words-2.txt").read_text().splitlines()[928]
    word = [0] + list(map(int, base))
    word[327], word[364] = 2, 7
    require(len(word) == M and set(word[1:]) == set(COLOURS) | {7}, "base palette")
    require(all(word[x] != word[y] or word[x] != word[x + y]
                for x in range(1, M // 2) for y in range(x, M - x)), "base improper")
    require([p for p in range(1, M // 2) if word[p] != word[M - p]] == [182],
            "unexpected base split")
    require(word.count(7) == 1, "unexpected seventh colour")
    for k in range(37):
        labels = [*range(146 - k, 146), 182]
        painted = word.copy()
        for p in labels:
            painted[M - p] = 7
        for r in range(219, 274):
            painted[r] = painted[M - r] = 7
        require([p for p in range(1, M // 2) if painted[p] != painted[M - p]] == labels,
                f"incorrect split labels for k={k}")
        sevens = [i for i in range(1, M) if painted[i] == 7]
        require(2 * min(sevens) > max(sevens), "seventh colour is outside the safe band")
        weights = Counter(min(p + q, M - p - q)
                          for p, q in combinations_with_replacement(labels, 2) if p != 182)
        require(all(219 <= r <= 273 for r in weights), "output outside middle band")
        direct = Counter()
        for x, y in combinations_with_replacement(sevens, 2):
            if x + y > M and painted[x + y - M] == 7:
                z = x + y - M
                direct[min(z, M - z)] += 1
        require(direct == weights, f"incorrect weights for k={k}")
        totals = {0}
        for weight in weights.values():
            totals |= {b + weight for b in totals}
        require(totals == set(range((k + 1) * (k + 2) // 2)), f"gap for k={k}")


def check_spectrum(directory):
    expected = list(map(int, OLD.read_text().splitlines()[2].split()[4:]))
    require(len(expected) == 23, "missing completion totals")
    spectrum = defaultdict(set)
    for k, total in enumerate(expected, 1):
        with (directory / f"counts-{k}.tsv").open(newline="") as file:
            rows = [(int(row["s"]), int(row["b"]), int(row["words"]))
                    for row in DictReader(file, delimiter="\t")]
        require(sum(n for _, _, n in rows) == total, f"pattern {k} total")
        require(len({(s, b) for s, b, _ in rows}) == len(rows), f"duplicate cell for pattern {k}")
        for s, b, n in rows:
            require(n > 0, "nonpositive cell")
            spectrum[s].add(b)
    require(set(spectrum) == set(range(2, 60)), "split range")
    gaps = {(s, b) for s, values in spectrum.items()
            for b in range(min(values), max(values) + 1) if b not in values}
    require(gaps == {(58, 25)} and sum(map(len, spectrum.values())) == 2356, "spectrum")
    require(all(spectrum[s] == set(range(2, 57)) for s in range(31, 43)), "full range")
    require([s for s in sorted(spectrum) if max(spectrum[s]) == s * (s + 1) // 2 - 1]
            == [2, 3], "quadratic equality")
    print("s\tmin_B\tmax_B\tmissing_interior_B")
    for s, values in sorted(spectrum.items()):
        print(s, min(values), max(values), "25" if s == 58 else "", sep="\t")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--counts", type=Path, help="directory produced by modular_families.py --details")
    args = parser.parse_args()
    cores = {k: core for k, core, _ in patterns()}
    check_examples(cores)
    check_seven_colours()
    data = {}
    for k, core in cores.items():
        domains, ordinary, wraps = model(core)
        clauses = [[(i, c) for i in ids] for ids, c, _ in ordinary]
        options = endpoint_options(domains, clauses)
        data[k] = domains, clauses, options
        check_losses(domains, clauses, wraps, options, k)
    distinguish_families(data)
    print("23 patterns separated, at most six losses, 64 edit combinations and seven-colour spectra checked")
    if args.counts:
        check_spectrum(args.counts)


if __name__ == "__main__":
    main()
