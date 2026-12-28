"""Regenerate and verify the pinned colour bound on the multiples of four."""

import subprocess
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path

LIMIT = 17
DIGEST = "a800466ed41bc97fe0f398877d25f14ad85447ed9daa9913ec857e017e93456b"


def encode(n, limit):
    """Colour 4·[2n]. Count exceptions to the two pinned colours on 8·[n]."""
    assert 2 <= n <= 68 and 0 <= limit < n
    sites = range(4, 8 * n + 1, 4)

    def v(x, c):
        return 5 * x + c + 1

    def t(i, j):
        return 2800 + i * (limit + 1) + j

    clauses = [[v(x, c) for c in range(5)] for x in sites]
    clauses.extend(
        [-v(x, c), -v(x, d)] for x in sites for c, d in combinations(range(5), 2)
    )
    for x, y in combinations_with_replacement(sites, 2):
        if x + y in sites:
            for c in range(5):
                clauses.append(
                    [-v(z, c) for z in ((x, x + y) if x == y else (x, y, x + y))]
                )
    clauses.extend([[v(8, 0)], [v(16, 1)]])
    # Order only the remaining colours, only by first use on the counted row.
    for i in range(1, n + 1):
        for c in (3, 4):
            clauses.append([-v(8 * i, c)] + [v(8 * j, c - 1) for j in range(1, i)])

    # A true count of at least j forces t(i,j). Exact prefix counts suffice
    # to extend any word satisfying the upper bound to the auxiliary variables.
    for i in range(1, n + 1):
        for j in range(1, min(limit + 1, i) + 1):
            if j < i:
                clauses.append([-t(i - 1, j), t(i, j)])
            prev = [-t(i - 1, j - 1)] if j > 1 else []
            clauses.append([v(8 * i, 0), v(8 * i, 1), *prev, t(i, j)])
    clauses.append([-t(n, limit + 1)])
    body = "".join(" ".join(map(str, row)) + " 0\n" for row in clauses)
    return f"p cnf {t(n, limit + 1)} {len(clauses)}\n{body}".encode("ascii")


def check(cmd, code, status):
    result = subprocess.run(
        cmd, check=False, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    )
    if result.returncode != code or status not in result.stdout.splitlines():
        raise RuntimeError(
            f"{cmd[0]} returned {result.returncode}\n{result.stdout[-500:]}"
        )
    print(cmd[0], status)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory", type=Path, help="output directory for generated proofs"
    )
    parser.add_argument("--encode-only", action="store_true")
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    cnf, drat, lrat = [
        args.directory / f"pins{LIMIT}.{ext}" for ext in ("cnf", "drat", "lrat")
    ]
    data = encode(68, LIMIT)
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("Unexpected CNF digest")
    cnf.write_bytes(data)
    print(cnf, DIGEST)
    if args.encode_only:
        return
    check(["cadical", "-q", "-c", "1800000", cnf, drat], 20, "s UNSATISFIABLE")
    check(["drat-trim", cnf, drat, "-L", lrat], 0, "s VERIFIED")
    check(["cake_lpr", cnf, lrat], 0, "s VERIFIED UNSAT")


if __name__ == "__main__":
    main()
