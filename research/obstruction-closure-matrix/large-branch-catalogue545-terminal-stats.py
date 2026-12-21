#!/usr/bin/env python3
"""Terminal-structure statistics of the catalogue of proper six-colourings of [1,545].

Run from the repository root with plain Python 3 (no third-party packages):

    python3 -B research/obstruction-closure-matrix/large-branch-catalogue545-terminal-stats.py

Optional arguments: one or more catalogue paths (default: research/all-545-words.txt and
research/all-545-words-2.txt, relative to the current directory).

What it checks and prints, for every word in the catalogue files:
  * format: length 545, letters in 1..6, colours numbered by first appearance;
  * distinctness across all files;
  * properness: no monochromatic a + b = c with 1 <= a <= b, c <= 545 (a = b counts),
    checked with per-class bit masks;
  * for each colour j, P_j = #{x <= 272 : w(x) = w(546 - x) = j} + [w(273) = j], and
    s = #{x <= 272 : w(x) != w(546 - x)} (the splits about 546); the identity
    sum_j P_j + s = 273; the histogram of min_j P_j; the histogram of s and the number
    of words with s >= 25;
  * class sizes: the largest class over the catalogue, and the range of the size of the
    class of 545.
A colour j can be given to 546 only if P_j = 0, so min_j P_j > 0 on every word says that
no catalogue word extends to 546 (as expected of proper words if S(6) = 545, and in any
case a direct check).

Lines starting with '#' are comments. Written as an independent check of the large-branch survey.
"""
import collections
import os
import sys
import time

N = 545
DEFAULT_FILES = ["research/all-545-words.txt", "research/all-545-words-2.txt"]


def read_words(paths):
    for path in paths:
        if not os.path.exists(path):
            sys.exit("missing catalogue file %s (run from the repository root)" % path)
        with open(path) as fh:
            for lineno, line in enumerate(fh, 1):
                line = line.strip()
                if not line or line.startswith("#"):
                    continue
                yield path, lineno, line


def canonical(word):
    seen = {}
    for ch in word:
        if ch not in seen:
            seen[ch] = str(len(seen) + 1)
    return "".join(seen[ch] for ch in word)


def class_positions(word):
    pos = {}
    for x, ch in enumerate(word, 1):
        pos.setdefault(ch, []).append(x)
    return pos


def proper(pos):
    """True when no class contains a, b, a + b (a = b allowed)."""
    for xs in pos.values():
        mask = 0
        for x in xs:
            mask |= 1 << x
        for a in xs:
            if (mask << a) & mask:
                return False
    return True


def main(argv):
    paths = argv[1:] or DEFAULT_FILES
    t0 = time.process_time()
    seen = set()
    n_words = 0
    bad_format = bad_canon = dup = improper = 0
    identity_fail = 0
    minp_hist = collections.Counter()
    s_hist = collections.Counter()
    s_ge_25 = 0
    largest = 0
    largest_where = None
    end_min, end_max = None, None
    min_minp = None
    for path, lineno, w in read_words(paths):
        n_words += 1
        if len(w) != N or set(w) - set("123456"):
            bad_format += 1
            continue
        if canonical(w) != w:
            bad_canon += 1
        if w in seen:
            dup += 1
        seen.add(w)
        pos = class_positions(w)
        if not proper(pos):
            improper += 1
        # pairs about 546: x and 546 - x, x = 1..272; site x is w[x - 1]
        P = collections.Counter()
        s = 0
        for x in range(1, 273):
            a = w[x - 1]
            b = w[546 - x - 1]
            if a == b:
                P[a] += 1
            else:
                s += 1
        P[w[273 - 1]] += 1
        if sum(P.values()) + s != 273:
            identity_fail += 1
        minp = min(P.get(c, 0) for c in "123456")
        minp_hist[minp] += 1
        s_hist[s] += 1
        if s >= 25:
            s_ge_25 += 1
        sizes = {c: len(xs) for c, xs in pos.items()}
        big = max(sizes.values())
        if big > largest:
            largest = big
            largest_where = (path, lineno)
        e = sizes[w[N - 1]]
        end_min = e if end_min is None else min(end_min, e)
        end_max = e if end_max is None else max(end_max, e)
    print("files:", ", ".join(paths))
    print("words read:", n_words)
    print("distinct words:", len(seen))
    print("bad format (length/alphabet):", bad_format)
    print("not in first-appearance colour order:", bad_canon)
    print("duplicates:", dup)
    print("improper words:", improper)
    print("identity sum_j P_j + s = 273 failures:", identity_fail)
    print("min_j P_j range: %d..%d" % (min(minp_hist), max(minp_hist)))
    print("min_j P_j histogram:", dict(sorted(minp_hist.items())))
    mode = max(minp_hist.items(), key=lambda kv: kv[1])
    print("min_j P_j mode: %d (%d words); words at 27: %d" % (mode[0], mode[1], minp_hist.get(27, 0)))
    print("words with some P_j = 0 (546 colourable):", minp_hist.get(0, 0))
    print("s range: %d..%d" % (min(s_hist), max(s_hist)))
    print("s histogram:", dict(sorted(s_hist.items())))
    print("words with s >= 25:", s_ge_25)
    print("largest class: %d sites (first at %s line %d)" % (largest, largest_where[0], largest_where[1]))
    print("class of 545: %d..%d sites" % (end_min, end_max))
    print("cpu_s: %.1f" % (time.process_time() - t0))
    ok = bad_format == 0 and dup == 0 and improper == 0 and identity_fail == 0
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
