#!/usr/bin/env python3
"""Replay fixed-prefix Schur obstructions and bind them to public Lean data."""

from collections import deque
from gzip import open as gzip_open
from itertools import permutations, product
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
LEAN = HERE.parents[2] / "lean/ClassicalSchur/LockedData545.lean"
N, K = 546, 6
IDS = set(range(1, 24)) - {2, 16, 19}


def require(test, message):
    if not test:
        raise ValueError(message)


def patterns():
    text = LEAN.read_text()
    blocks = re.findall(r"private def pattern(\d+) : List Nat :=(.*?)(?=\n(?:private )?def )", text, re.S)
    result = {}
    for label, body in blocks:
        parts = re.findall(r"\[([^\]]*)\]", body)
        values = [int(v) for part in parts for v in re.findall(r"\d+", part)]
        require(len(values) == 545 and all(0 <= x <= 6 for x in values), "invalid Lean pattern")
        result[int(label)] = values
    require(set(result) == set(range(1, 24)), "Lean pattern IDs differ")
    cores = re.search(r"def cores : List \(List Nat\) :=\s*\[(.*?)\]", text, re.S)
    require(cores is not None and [int(i) for i in re.findall(r"pattern(\d+)", cores.group(1))] == list(range(1, 24)), "Lean cores differ")
    return result


def merged_masks():
    result = {}
    for row in (DATA / "merged.tsv").read_text().splitlines():
        name, mask = row.split("\t")
        require(len(mask) == 546 and set(mask) <= set("0123456"), "invalid merged mask")
        result[int(name)] = mask
    require(set(result) == IDS, "merged IDs differ")
    return result


def bind(merged, originals):
    exceptional = {2: 1, 16: 10, 19: 7}
    for original in range(1, 24):
        mid = exceptional.get(original, original)
        mask = merged[mid][:98]
        fixed = [(int(c), originals[original][i]) for i, c in enumerate(mask) if c != "6"]
        require(any(all(target < 6 and perm[source] == target for source, target in fixed)
                    for perm in permutations(range(6))), f"no global colour mapping for {original}")


def domains(mask):
    return [set(), *({*range(K)} if c == "6" else {int(c)} for c in mask[:98] + "6" * (N - 98))]


def steps(d, deductions):
    for site, colour, source, other in deductions:
        if not (1 <= site <= N and 1 <= source <= N and 0 <= colour < K):
            continue
        if other == 0:
            lo, hi = sorted((site, source))
            if 2 * lo != hi:
                continue
            witnesses = (source,)
        else:
            if not 1 <= other <= N:
                continue
            a, b, z = sorted((site, source, other))
            if not (a < b < z and a + b == z):
                continue
            witnesses = (source, other)
        if colour not in d[site] or any(d[w] != {colour} for w in witnesses):
            continue
        d[site].remove(colour)
        if not d[site]:
            return True
    return False


def scope(d, proof):
    if steps(d, proof["up"]):
        return True
    for cut in proof["cuts"]:
        i, c = cut["site"], cut["colour"]
        if not (1 <= i <= N and 0 <= c < K and c in d[i] and len(d[i]) > 1):
            continue
        branch = [x.copy() for x in d]
        branch[i] = {c}
        if scope(branch, cut["proof"]):
            d[i].remove(c)
            if not d[i] or steps(d, cut["up"]):
                return True
    return False


def replay(mask, proof):
    d = domains(mask)
    if "initial" in proof:
        if steps(d, proof["initial"]):
            return True
        for cut in proof["removed"]:
            i, c = cut["site"], cut["colour"]
            if not (1 <= i <= N and 0 <= c < K and c in d[i] and len(d[i]) > 1):
                continue
            branch = [x.copy() for x in d]
            branch[i] = {c}
            if steps(branch, cut["assumed"]):
                d[i].remove(c)
                if not d[i] or steps(d, cut["committed"]):
                    return True
        return False
    return scope(d, proof["first"]) or (proof.get("second") is not None and scope(d, proof["second"]))


def rules_for(n):
    rules = [[] for _ in range(n + 1)]
    for z in range(2, n + 1):
        for a in range(1, z // 2 + 1):
            b = z - a
            if a == b:
                rules[a].append((0, z))
                rules[z].append((0, a))
            else:
                rules[a].extend(((b, z), (z, b)))
                rules[b].extend(((a, z), (z, a)))
                rules[z].extend(((a, b), (b, a)))
    return rules


def propagate(d, rules):
    queue = deque(i for i in range(1, len(d)) if d[i].bit_count() == 1)
    while queue:
        site = queue.popleft()
        bit = d[site]
        for other, target in rules[site]:
            if other and d[other] != bit:
                continue
            if d[target] & bit:
                d[target] ^= bit
                if not d[target]:
                    return True
                if d[target].bit_count() == 1:
                    queue.append(target)
    return False


def bits(mask):
    return [0, *(63 if c == "6" else 1 << int(c) for c in mask[:98] + "6" * (N - 98))]


def pivot_replay(d, pivots, rules):
    pos = 0
    leaves = 0

    def visit(d):
        nonlocal pos, leaves
        if propagate(d, rules):
            leaves += 1
            return
        require(pos < len(pivots), "missing pivot")
        pivot = pivots[pos]
        pos += 1
        require(type(pivot) is int and 1 <= pivot <= N and d[pivot].bit_count() >= 2, "invalid pivot")
        for colour in range(K):
            if d[pivot] & (1 << colour):
                child = d.copy()
                child[pivot] = 1 << colour
                visit(child)
    visit(d)
    require(pos == len(pivots), "unused pivots")
    return leaves


def self_test():
    # Exhaustively compare propagation with every proper two-colour assignment
    # on five sites. All initial colour domains are nonempty.
    n = 5
    rules = rules_for(n)
    triples = [(a, b, a + b) for a in range(1, n + 1)
               for b in range(a, n + 1) if a + b <= n]
    for masks in product((1, 2, 3), repeat=n):
        solutions = [cs for cs in product(range(2), repeat=n)
                     if all(masks[i] & (1 << c) for i, c in enumerate(cs))
                     and all(not (cs[a-1] == cs[b-1] == cs[z-1]) for a, b, z in triples)]
        d = [0, *masks]
        conflict = propagate(d, rules)
        require(not conflict or not solutions, "propagation rejected a solution")
        if not conflict:
            require(all(d[i+1] & (1 << c) for cs in solutions for i, c in enumerate(cs)),
                    "propagation deleted a solution colour")
    d = [set(), {0}, {0}, {0}]
    require(steps(d, [[2, 0, 1, 0]]), "doubled-summand control failed")
    d = [set(), {0}, {0}, {0}]
    require(steps(d, [[2, 0, 1, 3]]), "distinct-summand control failed")
    d = [set(), {0}, {0}, {0}]
    require(not steps(d, [[2, 0, 1, 1]]), "malformed witness accepted")


def main():
    self_test()
    print("small propagation and deduction controls passed", flush=True)
    masks = merged_masks()
    bind(masks, patterns())
    print("23 public Lean patterns bind to 20 first-98 masks", flush=True)
    with gzip_open(DATA / "merged-h98.jsonl.gz", "rt") as f:
        rows = [json.loads(line) for line in f]
    require(len(rows) == 20 and {r["id"] for r in rows} == IDS, "flat IDs differ")
    closed = set()
    for row in rows:
        mid, proof = row["id"], row["proof"]
        if proof["status"] == "closed":
            require(replay(masks[mid], proof), f"flat replay failed: {mid}")
            closed.add(mid)
    require(len(closed) == 14, "expected 14 flat proofs")
    for mid in (1, 3, 11, 15):
        with gzip_open(DATA / f"split-merged-h98-{mid}.json.gz", "rt") as f:
            proof = json.load(f)
        require(replay(masks[mid], proof), f"split replay failed: {mid}")
        closed.add(mid)
    require(closed == IDS - {5, 23}, "18-case coverage mismatch")
    print("18 flat or nested traces replayed", flush=True)
    rules = rules_for(N)
    candidate = json.loads((DATA / "branch-merged-h98-5-30000.json").read_text())
    leaves = pivot_replay(bits(masks[5]), candidate["pivots"], rules)
    print(f"ID 5: {len(candidate['pivots'])} pivots, {leaves} closed leaves", flush=True)
    root = bits(masks[23])
    require(not propagate(root, rules), "ID 23 root unexpectedly closed")
    options = [c for c in range(K) if root[99] & (1 << c)]
    require(options == [1, 3, 5], "ID 23 root options differ")
    files = {1: "assume-merged-h98-23-c1-48000.json", 3: "source-h99-23.json", 5: "assume-merged-h98-23-c5-48000.json"}
    for c in options:
        proof = json.loads((DATA / files[c]).read_text())
        child = root.copy()
        child[99] = 1 << c
        leaves = pivot_replay(child, proof["pivots"], rules)
        print(f"ID 23 colour {c}: {len(proof['pivots'])} pivots, {leaves} closed leaves", flush=True)
    print("PASS: all 20 first-98 masks refuted through site 546")


if __name__ == "__main__":
    main()
