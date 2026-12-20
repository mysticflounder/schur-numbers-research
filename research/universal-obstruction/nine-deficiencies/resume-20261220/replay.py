"""Reconstruct exact h=9 retry CNFs and recheck archived binary LRATs."""

import argparse
import subprocess
import tempfile
from collections import Counter, defaultdict
from hashlib import file_digest, sha256
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("assertions required")


def digest(p):
    with p.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def load(root):
    census = root / "five-complete.census"
    patterns = root / "five-complete.patterns"
    assert (
        digest(census)
        == "18974c58b7c2ae637e11f0471f2e7cfe706e5135777fe5f366a11e99b138c1b9"
    )
    assert (
        digest(patterns)
        == "95692dbd0309e31969029d6a427b7b6924ac713a7b473d148fac81d637e89649"
    )
    rows = defaultdict(list)
    for line in patterns.read_text().splitlines():
        key, w = line.split()
        rows[key].append(w)
    cases = {}
    for line in census.read_text().splitlines()[1:]:
        key, _, n, *sites = line.split()
        x = tuple(map(int, sites))
        w = rows.pop(key)
        assert x == tuple(sorted(set(x))) and len(x) == 11 and x[0] == 0 and x[-1] < 182
        assert len(w) == int(n) and sorted(set(w)) == w
        assert (
            sha256((" ".join(sites) + "\n" + "\n".join(w)).encode()).hexdigest() == key
        )
        gaps = {fold(b - a) for a, b in combinations(x, 2)}
        for option in w:
            assert len(option) == 91 and set(option) <= set("01245")
            assert {i for i, d in enumerate(option, 1) if d != "0"} == gaps
            assert 91 not in gaps or option[90] in "45"
        cases[key] = (x, w)
    assert (
        not rows
        and len(cases) == 1317
        and sum(len(w) for x, w in cases.values()) == 30039
    )
    return cases


def fold(i):
    t = i % 182
    return min(t, 182 - t)


def reconstruct(audit, x, words):
    # Reuse the pre-existing independent base encoder only. Neither the
    # production encoder nor the retry generator is imported.
    rules = audit["Rules"]()
    rules.common(9, 3)
    left = rules.top + 1
    assert left == 1760
    rules.instance(x, words)
    first = rules.top - len(words) + 1
    count = sum(all((v + s) % 91 for v in x) for s in range(182))
    g, h, m = audit["good"], audit["hole"], audit["mark"]
    # Add the upper bounds and require a unique choice for each witness.
    labels = range(1, 91)
    hues = range(4)
    flags = range(rules.top + 1, rules.top + 91)
    rules.top += 90
    for t, var in enumerate(flags, 1):
        rules.add(-h(t), m(t, 0), m(t, 1), var)
    rules.cap(list(flags), 5)
    for start, n in ((left, count), (left + count, count), (first, len(words))):
        for a, b in combinations(range(start, start + n), 2):
            rules.add(-a, -b)
    # Signed sums of all ordered good labels, including equal summands.
    ban0 = rules.top
    rules.top += 728

    def ban(t, c):
        return ban0 + 4 * (t - 1) + c + 1

    def only(t, c):
        return ban(t, c) + 364

    for i, d in enumerate(words[0], 1):
        if d != "0":
            rules.add(ban(i, 0))
            rules.add(ban(i, 1))
    for i in labels:
        for j in range(i, 91):
            for c in hues:
                rules.add(-g(i, c), -g(j, c), ban(fold(i + j), c))
                if i != j:
                    rules.add(-g(i, c), -g(j, c), ban(j - i, c))
    for t in range(1, 92):
        for c in hues:
            rules.add(-ban(t, c), -m(t, c))
            rules.add(only(t, c), *(-ban(t, b) for b in hues if b != c))
    for a, b in combinations(range(1, 92), 2):
        diagonals = {b - a, fold(a + b)}
        for c in hues:
            for t in diagonals - {91}:
                rules.add(h(t), *(-only(i, c) for i in {a, b} | diagonals))
    # Prefix counters for >=9. At rank j choose either an earlier
    # witness of the same rank, or the current bit and rank j-1.
    count_id = {}
    for i in labels:
        for j in range(1, min(i, 9) + 1):
            rules.top += 1
            count_id[i, j] = rules.top
            prefix = [-rules.top]
            if i > j:
                prefix.append(count_id[i - 1, j])
            rules.add(*prefix, h(i))
            if j > 1:
                rules.add(*prefix, count_id[i - 1, j - 1])
    rules.add(count_id[90, 9])
    for token, w in enumerate(words, first):
        used = [i for i in labels if w[i - 1] in "45"]
        odd = sum(i & 1 for i in used)
        if len(used) > 5 or odd > 3:
            rules.add(-token)
        else:
            for i in labels:
                if w[i - 1] == "0":
                    if len(used) == 5:
                        rules.add(-token, -h(i), m(i, 0), m(i, 1))
                    if odd == 3 and i & 1:
                        rules.add(-token, -h(i))
    clauses = sorted({tuple(sorted(set(row))) for row in rules.allowed})
    return rules.top, clauses


def check(work, root, checker):
    checker = checker.resolve(strict=True)
    cases = load(root)
    audit_path = root / "pivot-audit.py"
    assert (
        digest(audit_path)
        == "0c417eed0349929ebd72da1664aaab5f8a5009886f40104dc05576ba8e0c76c5"
    )
    assert (
        digest(checker)
        == "688e465d65451c089fb6509785b4e929e8725d81e3cb1d689b3ec5c600f96ea9"
    )
    audit = run_path(str(audit_path))
    keys = (work / "keys").read_text().split()
    assert keys and len(keys) == len(set(keys)) and set(keys) <= cases.keys()
    meta = {}
    for line in (work / "formulas.tsv").read_text().splitlines():
        k, *fields = line.split()
        assert k not in meta
        meta[k] = list(map(int, fields))
    assert set(meta) == set(keys)
    seen = {}
    for line in (work / "receipts").read_text().splitlines():
        k, status, formula, *proof = line.split()
        assert k in keys and k not in seen
        seen[k] = status
        assert status in ("UNKNOWN", "VERIFIED")
        if status == "UNKNOWN":
            assert not proof
            continue
        x, words = cases[k]
        n, clauses = reconstruct(audit, x, words)
        assert meta[k] == [len(words), n, len(clauses)]
        cnf = work / "formulas" / (k + ".augmented.cnf")
        lrat = work / "results" / (k + ".lrat")
        assert digest(cnf) == formula and proof == [digest(lrat)]
        assert "s UNSATISFIABLE" in lrat.with_suffix(".solve").read_text().splitlines()
        assert "s VERIFIED UNSAT" in lrat.with_suffix(".check").read_text().splitlines()
        with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
            rebuilt = Path(tmp) / "regenerated.cnf"
            with rebuilt.open("w") as f:
                print("p cnf", n, len(clauses), file=f)
                for row in clauses:
                    print(*row, 0, file=f)
            assert rebuilt.read_bytes() == cnf.read_bytes()
            p = subprocess.run(
                [checker, rebuilt, lrat], check=False, capture_output=True, timeout=240
            )
            assert p.returncode == 0 and p.stdout.splitlines() == [
                b"s VERIFIED UNSAT"
            ], (p.returncode, p.stdout[:300])
        print(
            k,
            status,
            formula,
            proof[0],
            len(words),
            n,
            len(clauses),
            ",".join(map(str, x)),
            flush=True,
        )
    assert set(seen) == set(keys)
    print(
        "complete", work.name, len(keys), Counter(seen.values())["VERIFIED"], flush=True
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("root", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    check(args.work, args.root, args.checker)
