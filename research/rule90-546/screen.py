"""Test five-colourability of the complements. UNKNOWN is never an exclusion."""

import csv
import subprocess
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, product
from pathlib import Path


def triples(sites):
    domain = set(sites)
    for x in sites:
        for y in sites:
            if y > x:
                break
            if x + y in domain:
                yield x, y, x + y


def encode(sites, k):
    sites = sorted(sites)
    variables = {x: tuple(range(k * i + 1, k * i + k + 1)) for i, x in enumerate(sites)}
    clauses = []
    seen = [[] for _ in range(k)]
    for x in sites:
        group = variables[x]
        clauses.append(group)
        clauses.extend((-a, -b) for a, b in combinations(group, 2))
        # Rename colours in order of first use.
        for j in range(1, k):
            clauses.append([-group[j], *seen[j - 1]])
        for j in range(k):
            seen[j].append(group[j])
    for x, y, z in triples(sites):
        clauses.extend(
            (-a, -b, -c) if x != y else (-a, -c)
            for a, b, c in zip(variables[x], variables[y], variables[z])
        )
    text = f"p cnf {k * len(sites)} {len(clauses)}\n"
    text += "".join(" ".join(map(str, row)) + " 0\n" for row in clauses)
    return text.encode(), variables


def valid(colours):
    return all(
        colours.get(x + y) != a
        for x, a in colours.items()
        for y, b in colours.items()
        if a == b
    )


def solve(sites, k, cap, solver):
    cnf, mapping = encode(sites, k)
    opts = ["-c", str(cap)] if solver == "cadical" else [f"--conflicts={cap}"]
    proc = subprocess.run(
        [solver, "-q", *opts], input=cnf, capture_output=True, check=False
    )
    lines = proc.stdout.decode().splitlines()
    if proc.returncode == 20 and "s UNSATISFIABLE" in lines:
        return "UNSAT", ""
    if proc.returncode == 0 and ("c UNKNOWN" in lines or "s UNKNOWN" in lines):
        return "UNKNOWN", ""
    if proc.returncode == 10 and "s SATISFIABLE" in lines:
        model = {
            int(v) for line in lines if line.startswith("v ") for v in line.split()[1:]
        }
        colouring = {}
        for x, group in mapping.items():
            (colour,) = (j for j, v in enumerate(group) if v in model)
            colouring[x] = colour
        if not valid(colouring):
            raise ValueError("Invalid SAT assignment")
        return "SAT", "".join(map(str, colouring.values()))
    raise RuntimeError((proc.returncode, lines[-4:], proc.stderr[:500]))


def self_test(solver):
    for k, n in [(1, 1), (2, 4), (3, 13), (4, 44)]:
        for more in range(2):
            actual, _ = solve(range(1, n + more + 1), k, 500000, solver)
            assert actual == ("UNSAT" if more else "SAT"), (k, n, actual)
    for mask in range(1, 128):
        s = [i + 1 for i in range(7) if mask >> i & 1]
        answer = any(valid(dict(zip(s, w))) for w in product(range(2), repeat=len(s)))
        assert solve(s, 2, 10000, solver)[0] == ("SAT" if answer else "UNSAT")
    print(
        "Passed 8 Schur boundary tests and all 127 nonempty subsets of [1,7] with two colours."
    )


def trial(job):
    i, word, limit, solver = job
    s = set(range(1, 547)) - word
    d = next((d for d in range(1, 4) if all(x * d in s for x in range(1, 162))), None)
    if d:
        return i, len(word), "S5", d, "-"
    status, model = solve(s, 5, limit, solver)
    return i, len(word), status, "-", model or "-"


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sets", type=Path)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--solver", choices=["cadical", "kissat"], default="cadical")
    parser.add_argument("--conflicts", type=int, default=30000)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    self_test(args.solver)
    with args.sets.open() as f:
        jobs = [
            (
                int(row["id"]),
                set(map(int, row["sites"].split(","))),
                args.conflicts,
                args.solver,
            )
            for row in csv.DictReader(f, delimiter="\t")
        ]
    assert [job[0] for job in jobs] == list(range(1, 144))
    assert len({frozenset(job[1]) for job in jobs}) == 143
    assert all(
        546 in sites
        and min(sites) >= 1
        and max(sites) == 546
        and not any(triples(sorted(sites)))
        for _, sites, _, _ in jobs
    )
    with args.output.open("w") as out, ProcessPoolExecutor(args.workers) as pool:
        print("id", "size", "status", "d", "model", sep="\t", file=out)
        for row in pool.map(trial, jobs):
            print(*row, sep="\t", file=out, flush=True)
