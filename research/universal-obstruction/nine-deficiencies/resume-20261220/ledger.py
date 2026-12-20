"""Check the resumed ledger from the five-projection directory."""

import argparse
from pathlib import Path

from replay import digest, load

BATCHES = {
    "tight-fast-timeouts": 53,
    "tight-final-chunk": 21,
    "tight-long-20261220": 3,
    "tight-rest-20261220": 4,
    "tight-fresh-20261220": 4,
}


def rows(path):
    return [line.split() for line in path.read_text().splitlines()]


def verify(audit):
    census = load(Path(".."))
    prior = audit / "prior.out"
    assert (
        digest(prior)
        == "33c10f6595e2d1378c7224b0059466c653050d91788b93f4a1706fa95173bc63"
    )
    before = {k: sources for k, *sources in rows(prior)[4:]}
    assert len(before) == 1236 and before.keys() <= census.keys()
    frontier = census.keys() - before.keys()
    old = Path("tight-retry/receipts")
    assert (
        digest(old)
        == "08290023b828af15c318d1aa8bb77f3ba8eaa1a1f05ea66b01bc6a1d97c4b188"
    )
    repeat = {k: f for k, s, f, *_ in rows(old) if s == "UNKNOWN"}
    assert len(repeat) == 7 and repeat.keys() <= frontier
    seen, added, formulas = {}, set(), {}
    for name, size in BATCHES.items():
        d = Path(name)
        manifest = rows(d / "complete.sha256")
        assert sorted(x for _, x in manifest) == ["formulas.tsv", "keys", "receipts"]
        for sha, x in manifest:
            assert digest(d / x) == sha
        keys = (d / "keys").read_text().split()
        receipts = rows(d / "receipts")
        assert len(keys) == len(receipts) == len(set(keys)) == size
        assert set(keys) == {k for k, *_ in receipts}
        if name == "tight-fresh-20261220":
            assert seen.keys() == frontier
            assert set(keys) <= frontier - added
            assert {k[:10] for k in keys} == {
                "79539ac636",
                "5c529ba207",
                "d6bc265e76",
                "a5f569290a",
            }
        else:
            assert set(keys) <= frontier - seen.keys()
        expected = []
        for k, status, f, *proof in receipts:
            assert status in ("UNKNOWN", "VERIFIED")
            assert (k in repeat) == name.startswith(("tight-long-", "tight-rest-"))
            assert f == formulas.setdefault(k, f)
            assert digest(d / "formulas" / (k + ".augmented.cnf")) == f
            if k in repeat:
                assert f == repeat[k]
            seen[k] = status, name
            if status == "UNKNOWN":
                assert not proof
                log = d / "results" / (k + ".solve")
                assert "c UNKNOWN" in log.read_text().splitlines()
                continue
            x, words = census[k]
            assert len(proof) == 1
            expected.append(
                [k, status, f, proof[0], str(len(words)), ",".join(map(str, x))]
            )
            added.add(k)
        *successes, end = rows(audit / (name + ".replay"))
        assert end == ["complete", name, str(size), str(len(expected))]
        assert [[k, s, f, p, n, x] for k, s, f, p, n, _, _, x in successes] == expected
    assert seen.keys() == frontier
    current = rows(audit / "combined.out")
    assert current[:2] == rows(prior)[:2]
    checked = before | {k: ["retry"] for k in added}
    assert (
        current[2]
        == (
            f"retry ('UNKNOWN', {len(frontier - added)}) ('VERIFIED', {3 + len(added)})"
        ).split()
    )
    assert current[3] == [
        "checked",
        str(len(checked)),
        "open",
        str(len(frontier - added)),
        "overlap",
        "12",
    ]
    assert current[4:] == [[k, *checked[k]] for k in sorted(checked)]
    print("status\tkey\toptions\tsites\tbatch")
    for k in sorted(frontier, key=lambda k: (seen[k][0], len(census[k][1]), k)):
        x, w = census[k]
        s, name = seen[k]
        print(s, k, len(w), ",".join(map(str, x)), name, sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path)
    verify(parser.parse_args().audit)
