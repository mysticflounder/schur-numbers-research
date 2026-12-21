#!/usr/bin/env python3
"""Count catalogue 545-words that are Rigid with 545 in place of 546.

Run from the repository root with plain Python 3 (no third-party packages):

    python3 -B research/obstruction-closure-matrix/large-branch-catalogue545-rigid.py            # every 30th word
    python3 -B research/obstruction-closure-matrix/large-branch-catalogue545-rigid.py --step 1   # every word

Definitions follow lean/ClassicalSchur/TerminalSaturation546.lean (Blocked) and
lean/ClassicalSchur/TerminalTwo546.lean (Rigid), with 545 in place of 546 and sites
restricted to [1,545]:
  Blocked(w, i, z) :<-> (exists a, b in S_i with a + b = z) or (exists a, b in S_i with
                        a + z = b) or 2z in S_i, where S_i = {x in [1,545] : w(x) = i};
  Rigid(w) :<-> every z != 545 with w(z) = w(545) is Blocked in each colour i != w(545).
The sample is word indices 0, step, 2*step, ... of the non-comment lines of the file
(default research/all-545-words.txt, step 30).  Each sampled word is also checked proper.
Written as an independent check of the large-branch survey.
"""
import argparse
import collections
import sys
import time

N = 545
FULL = (1 << (N + 1)) - 2  # bits 1..N


def words(path):
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if line and not line.startswith("#"):
                yield line


def analyse(w):
    pos = collections.defaultdict(list)
    for x, ch in enumerate(w, 1):
        pos[ch].append(x)
    masks = {}
    for ch, xs in pos.items():
        m = 0
        for x in xs:
            m |= 1 << x
        masks[ch] = m
    proper = all(not ((masks[ch] << a) & masks[ch]) for ch, xs in pos.items() for a in xs)
    blocked = {}
    for ch, xs in pos.items():
        m = masks[ch]
        b = 0
        for a in xs:
            b |= (m << a) | (m >> a)  # z = a + b' ;  z + a in S
        for y in xs:
            if y % 2 == 0:
                b |= 1 << (y // 2)  # 2z in S
        blocked[ch] = b & FULL
    L = w[N - 1]
    t = masks[L] & ~(1 << N)
    rigid = all((t & ~blocked[ch]) == 0 for ch in masks if ch != L)
    return proper, rigid, len(pos[L])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--file", default="research/all-545-words.txt")
    ap.add_argument("--step", type=int, default=30)
    args = ap.parse_args()
    t0 = time.process_time()
    sampled = rigid = improper = 0
    sizes_rigid = []
    sizes_all = []
    for idx, w in enumerate(words(args.file)):
        if idx % args.step:
            continue
        if len(w) != N or set(w) - set("123456"):
            sys.exit("bad word at index %d" % idx)
        sampled += 1
        p, r, k = analyse(w)
        improper += not p
        sizes_all.append(k)
        if r:
            rigid += 1
            sizes_rigid.append(k)
    print("file:", args.file, "step:", args.step)
    print("sampled words:", sampled, "improper:", improper)
    print("Rigid at 545:", rigid, "(%.2f %%)" % (100.0 * rigid / sampled))
    if sizes_rigid:
        print("endpoint class sizes of Rigid words: %d..%d" % (min(sizes_rigid), max(sizes_rigid)))
    print("endpoint class sizes of all sampled words: %d..%d" % (min(sizes_all), max(sizes_all)))
    dec_all = collections.Counter(k // 10 * 10 for k in sizes_all)
    dec_rig = collections.Counter(k // 10 * 10 for k in sizes_rigid)
    print("by decade of endpoint class size (Rigid / sampled):",
          ", ".join("%d-%d: %d/%d" % (d, d + 9, dec_rig.get(d, 0), dec_all[d]) for d in sorted(dec_all)))
    print("Rigid endpoint sizes histogram:", dict(sorted(collections.Counter(sizes_rigid).items())))
    print("cpu_s: %.1f" % (time.process_time() - t0))
    return 0 if improper == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
