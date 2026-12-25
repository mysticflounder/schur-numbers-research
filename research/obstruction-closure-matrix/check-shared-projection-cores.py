"""Check shared constraints in minimum-split projections of fixed profiles."""

import argparse
import json
import runpy
import subprocess
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARTIFACTS = HERE.parents[1] / "scratch/shared-projection-core-replay"
PROJECTION = runpy.run_path(str(HERE / "check-minimum-split-projection.py"))


def scaled_bans(terminal, d):
    n = 546 // d
    t = {x // d for x in terminal if x % d == 0}
    extra = {182 // d} if 182 % d == 0 and terminal.isdisjoint({182, 364}) else set()
    raw, bans = PROJECTION["quotient"](n, t, extra)
    # Share labels across profiles without identifying the forced centre split.
    canonical = {x: min(x, n - x) if 3 * min(x, n - x) != n else x for x in raw}
    rename = {v: canonical[x] for x, v in raw.items()}
    assert all(rename[group] == canonical[x] for x, group in raw.items())
    assert len(set(rename.values())) == len(set(raw.values()))
    return {tuple(sorted(rename[x] for x in e)) for e in bans}


def four_colour_copies(n, bans):
    """Identify images of every Schur triple through 45 using shared bans."""
    nodes = set().union(*bans)
    triples = [(a, b, a + b) for a in range(1, 45) for b in range(a, 46 - a)]
    copies = set()
    for multiplier in range(1, n // 2 + 1):
        if n // gcd(multiplier, n) <= 45:
            continue
        low = [min(i * multiplier % n, -i * multiplier % n) for i in range(46)]
        centres = (n // 3, 2 * n // 3) if n % 3 == 0 else (0,)
        for centre in centres:
            image = [centre if 3 * x == n else x for x in low]
            sites = tuple(sorted(set(image[1:])))
            if sites in copies or not set(sites) <= nodes:
                continue
            for a, b, z in triples:
                projected = sorted({image[a], image[b], image[z]})
                if not any(
                    sub in bans
                    for k in range(1, len(projected) + 1)
                    for sub in combinations(projected, k)
                ):
                    break
            else:
                copies.add(sites)
    return sorted(copies)


def solve(name, d, bans, seconds, use_palettes, colours=5):
    palettes = four_colour_copies(546 // d, bans) if use_palettes else []
    original = bans
    bans = {
        q for q in bans if len(q) <= 2 or all(p not in bans for p in combinations(q, 2))
    }
    nodes = {i: i for q in bans for i in q}
    cnf = ARTIFACTS / f"{name}.cnf"
    log = ARTIFACTS / f"{name}.log"
    trace = ARTIFACTS / f"{name}.lrat"
    var, rows = PROJECTION["write_cnf"](cnf, nodes, bans, colours, True)
    if palettes:
        _, clauses = cnf.read_text().split("\n", 1)
        palette_rows = [
            " ".join(str(var[x, c]) for x in sites) + " 0\n"
            for sites in palettes
            for c in range(colours)
        ]
        rows += len(palette_rows)
        cnf.write_text(f"p cnf {len(var)} {rows}\n" + clauses + "".join(palette_rows))
    with log.open("w") as f:
        run = subprocess.run(
            [
                "cadical",
                "-t",
                str(seconds),
                "--lrat",
                "--no-binary",
                str(cnf),
                str(trace),
            ],
            stdout=f,
            stderr=subprocess.STDOUT,
            timeout=seconds + 15,
            check=False,
        )
    out = log.read_text().splitlines()
    if run.returncode == 20 and "s UNSATISFIABLE" in out:
        replay = subprocess.run(
            ["cake_lpr", str(cnf), str(trace)],
            capture_output=True,
            text=True,
            check=True,
        )
        assert "s VERIFIED UNSAT" in replay.stdout.splitlines(), replay
        status = "UNSAT checked"
    elif run.returncode == 10 and "s SATISFIABLE" in out:
        lits = {
            int(x) for line in out if line.startswith("v ") for x in line[2:].split()
        }
        word = {}
        for x in nodes:
            [word[x]] = [c for c in range(colours) if var[x, c] in lits]
        assert all(len({word[x] for x in q}) > 1 for q in original)
        assert all(len({word[x] for x in sites}) == colours for sites in palettes)
        status = "SAT checked"
    elif run.returncode == 0 and "c UNKNOWN" in out:
        status = "UNKNOWN"
    else:
        raise ValueError((name, run.returncode, out[-4:]))
    return (
        f"{name}: {len(nodes)} sites, {len(bans)}/{len(original)} bans, "
        f"{len(palettes)} all-five palettes, {rows} clauses, {status}"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=int, default=25, help="CaDiCaL limit per run")
    parser.add_argument("--four-colour-control", action="store_true")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    ARTIFACTS.mkdir(parents=True, exist_ok=True)
    if args.four_colour_control:
        bans = {
            tuple(sorted({a, b, a + b})) for a in range(1, 45) for b in range(a, 46 - a)
        }
        print(solve("four-colour-control", 1, bans, args.seconds, False, colours=4))
        return
    recorded = json.loads((HERE / "large-branch-witnesses546.json").read_text())
    bank = {int(k): set(terminal) for k, terminal in recorded["witnesses"].items()}
    runs = [
        ("even-pair", 2, (34, 37), False),
        ("even-pair-with-palettes", 2, (34, 37), True),
        ("even-all", 2, (34, 35, 36, 37, 38), False),
        ("thirds-all", 3, (33, 34, 35, 36, 37, 38), False),
        ("thirds-pair", 3, (34, 36), False),
        ("sixths-pair", 6, (34, 36), False),
    ]
    with ThreadPoolExecutor(max_workers=len(runs)) as pool:
        jobs = []
        for name, d, sizes, palettes in runs:
            bans = set.intersection(*(scaled_bans(bank[size], d) for size in sizes))
            jobs.append(pool.submit(solve, name, d, bans, args.seconds, palettes))
        for job in jobs:
            print(job.result(), flush=True)


if __name__ == "__main__":
    main()
