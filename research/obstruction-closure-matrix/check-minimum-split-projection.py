"""Quotient fixed terminal sets by their unsplit complementary pairs."""

import argparse
import json
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
WITNESSES = HERE / "large-branch-witnesses546.json"
ARTIFACTS = HERE.parents[1] / "scratch/outside-locked-projection"


def quotient(n, terminal, extra):
    complement = set(range(1, n)) - terminal
    group = {
        x: min(x, n - x) if n - x in complement and min(x, n - x) not in extra else x
        for x in complement
    }
    bans = {
        tuple(sorted({group[x], group[y], group[x + y]}))
        for x in complement
        for y in range(x, n - x)
        if y in complement and x + y in complement
    }
    bans.update(tuple(sorted((group[x], group[n - x]))) for x in extra)
    return group, bans


def proper(word):
    return all(
        word[x] != word[y] or word[x] != word[x + y]
        for x in range(1, len(word))
        for y in range(1, len(word) - x)
    )


def verify(n, terminal, extra, word):
    splits = {x for x in range(1, (n + 1) // 2) if word[x] != word[n - x]}
    forced = {min(x, n - x) for x in terminal - {n}}
    return (
        proper(word)
        and splits == forced | extra
        and {x for x in range(1, n + 1) if word[x] == 0} == terminal
    )


def oracle():
    checked, witnesses = 0, 0
    for n in (6, 8, 10):
        for pins in product((0, 1), repeat=n - 1):
            terminal = {i for i, pin in enumerate(pins, 1) if pin} | {n}
            if any(x + y in terminal for x in terminal for y in terminal):
                continue
            free = sorted(set(range(1, n)) - terminal)
            labels = [p for p in range(1, n // 2) if p in free and n - p in free]
            direct = set()
            for colours in product((1, 2), repeat=len(free)):
                word = [0] * (n + 1)
                for x, colour in zip(free, colours, strict=True):
                    word[x] = colour
                if proper(word):
                    direct.add(tuple(word))
            lifted = set()
            for mask in product((False, True), repeat=len(labels)):
                extra = {p for p, keep in zip(labels, mask, strict=True) if keep}
                group, bans = quotient(n, terminal, extra)
                keys = sorted(set(group.values()))
                for values in product((1, 2), repeat=len(keys)):
                    colours = dict(zip(keys, values, strict=True))
                    if all(len({colours[x] for x in q}) > 1 for q in bans):
                        word = tuple(
                            colours[group[x]] if x in group else 0 for x in range(n + 1)
                        )
                        assert verify(n, terminal, extra, word)
                        lifted.add(word)
                checked += 1
            assert lifted == direct, (n, terminal)
            witnesses += len(lifted)
    print(
        f"Oracle matched {checked} split specifications and {witnesses} colourings.",
        flush=True,
    )


def write_cnf(path, group, bans, k, precedence):
    sites = sorted(set(group.values()))
    var = {(x, c): 1 + i * k + c for i, x in enumerate(sites) for c in range(k)}
    clauses = []
    for x in sites:
        row = [var[x, c] for c in range(k)]
        clauses.append(row)
        clauses.extend([-a, -b] for a, b in combinations(row, 2))
    for ban in sorted(bans):
        clauses.extend([-var[x, c] for x in ban] for c in range(k))
    variables = len(var)
    if precedence:
        for i, x in enumerate(sites):
            for c in range(1, k):
                earlier = [var[y, c - 1] for y in sites[:i]]
                clauses.append([-var[x, c], *earlier])
    with path.open("w") as out:
        out.write(f"p cnf {variables} {len(clauses)}\n")
        for clause in clauses:
            out.write(" ".join(map(str, clause)) + " 0\n")
    return var, len(clauses)


def run(
    solver,
    seconds,
    n,
    terminal,
    extra,
    k=5,
    name=None,
    *,
    precedence=False,
    trace=False,
):
    name = name or f"k{len(terminal)}-e{len(extra)}"
    if precedence:
        name += "-ordered"
    group, bans = quotient(n, terminal, extra)
    bans = {
        ban
        for ban in bans
        if len(ban) != 3 or all(pair not in bans for pair in combinations(ban, 2))
    }
    degree = Counter(x for ban in bans for x in ban)
    sites = set(group.values())
    min_degree = min(degree[x] for x in sites)
    cnf = ARTIFACTS / f"{name}.cnf"
    proof = ARTIFACTS / f"{name}.lrat"
    var, count = write_cnf(cnf, group, bans, k, precedence)
    cmd = [solver, "-t", str(seconds), str(cnf)]
    if trace:
        cmd += ["--lrat", "--no-binary", str(proof)]
    log = ARTIFACTS / f"{name}.log"
    with log.open("w") as out:
        result = subprocess.run(
            cmd, stdout=out, stderr=subprocess.STDOUT, timeout=seconds + 10, check=False
        )
    lines = log.read_text().splitlines()
    if result.returncode == 20 and "s UNSATISFIABLE" in lines:
        status = "UNSAT"
    elif result.returncode == 10 and "s SATISFIABLE" in lines:
        literals = {
            v
            for line in lines
            if line.startswith("v ")
            for num in line[2:].split()
            if (v := int(num)) > 0
        }
        word = [0] * (n + 1)
        for x, g in group.items():
            [word[x]] = [c + 1 for c in range(k) if var[g, c] in literals]
        assert verify(n, terminal, extra, word)
        status = "SAT"
    elif result.returncode == 0 and "c UNKNOWN" in lines:
        status = "UNKNOWN"
    else:
        raise RuntimeError(
            f"{name}: unexpected solver status {result.returncode}, see {log}"
        )
    print(
        f"{name}: splits={len(terminal) - 1 + len(extra)} groups={len(sites)} "
        f"bans={len(bans)} min_degree={min_degree} clauses={count} {status}",
        flush=True,
    )
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="*", type=int)
    parser.add_argument("--seconds", type=int, default=30)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--precedence", action="store_true")
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    ARTIFACTS.mkdir(parents=True, exist_ok=True)
    oracle()
    for name, n, terminal, extra in [("sat", 5, {2, 5}, set()), ("unsat", 6, {6}, {2})]:
        assert (
            run(
                args.solver,
                args.seconds,
                n,
                terminal,
                extra,
                2,
                name,
                precedence=args.precedence,
                trace=args.trace,
            )
            == name.upper()
        )
    data = json.loads(WITNESSES.read_text())
    n = data["N"]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs = []
        for size in args.sizes:
            terminal = set(data["witnesses"][str(size)])
            assert n in terminal and len(terminal) == size
            assert all(x + y not in terminal for x in terminal for y in terminal)
            extra = set() if {182, 364} & terminal else {182}
            jobs.append(
                pool.submit(
                    run,
                    args.solver,
                    args.seconds,
                    n,
                    terminal,
                    extra,
                    precedence=args.precedence,
                    trace=args.trace,
                )
            )
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
