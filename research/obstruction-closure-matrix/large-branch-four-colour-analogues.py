#!/usr/bin/env python3
"""Reproduce the four-colour (level-5 analogue) rows of the large-branch survey table with Kissat.

Run from the repository root with plain Python 3 (no third-party packages; needs a kissat binary):

    python3 -B research/obstruction-closure-matrix/large-branch-four-colour-analogues.py [--limit 120] [--jobs 4]
        [--kissat PATH] [--rows all|boundary]

Each instance asks for an r-colouring of a site set with no monochromatic x + y = z, x <= y,
x = y included, all three sites inside the set.  The CNF has one variable per (site, colour),
at-least-one and pairwise at-most-one clauses, one clause per triple and colour, and value
precedence (colour c >= 1 may be used only after colour c - 1 has been used on a smaller site).
Every SAT model is decoded and checked against all triples by a separate loop.  Every solver
call runs under the `timeout` command (limit + 15 s) and kissat --time=LIMIT.  CNF files are
written to a temporary directory and deleted.

Rows (survey section "Solver measurements on analogues"):
  [1,45]                                   recorded UNSAT, 1.16 CPU-s
  [1,161] minus B40 = [1,39] u [80,158]    recorded UNSAT, 30.3 s
  Core4(32,64) = [1,32] u [65,128]         recorded UNSAT, 113.0 CPU-s  (complement of I161)
  Core4(28,64), Core4(24,64)               recorded UNKNOWN at 30 s
  Core4(p,64), p = 20, 16, 12              recorded SAT, models checked
plus the oracles [1,13] SAT / [1,14] UNSAT (3 colours) and [1,44] SAT (4 colours), and the
level-5 boundary rungs Core4(21,64) and Core4(22,64) on request (--rows boundary).
"""
import argparse
import concurrent.futures as cf
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time


def colour_cnf(sites, r):
    sites = sorted(sites)
    S = set(sites)
    nv = 0
    v = {}
    cls = []
    for x in sites:
        for c in range(r):
            nv += 1
            v[x, c] = nv
    for x in sites:
        cls.append([v[x, c] for c in range(r)])
        for c in range(r):
            for d in range(c + 1, r):
                cls.append([-v[x, c], -v[x, d]])
    ntr = 0
    for i, x in enumerate(sites):
        for y in sites[i:]:
            if x + y in S:
                ntr += 1
                for c in range(r):
                    cls.append([-v[x, c], -v[x + y, c]] if x == y else [-v[x, c], -v[y, c], -v[x + y, c]])
    prev = None
    for x in sites:
        u = []
        for c in range(r):
            nv += 1
            u.append(nv)
        for c in range(r):
            cls.append([-v[x, c], u[c]])
            if prev is None:
                cls.append([-u[c], v[x, c]])
                if c >= 1:
                    cls.append([-v[x, c]])
            else:
                cls.append([-prev[c], u[c]])
                cls.append([-u[c], prev[c], v[x, c]])
                if c >= 1:
                    cls.append([-v[x, c], prev[c - 1]])
        prev = u
    return nv, cls, v, ntr


def check_colouring(col):
    S = sorted(col)
    Sset = set(S)
    for i, x in enumerate(S):
        for y in S[i:]:
            z = x + y
            if z in Sset and col[x] == col[y] == col[z]:
                return False
    return True


def run(name, sites, r, limit, kissat, tmpdir):
    nv, cls, v, ntr = colour_cnf(sites, r)
    fd, path = tempfile.mkstemp(suffix=".cnf", dir=tmpdir)
    with os.fdopen(fd, "w") as fh:
        fh.write("p cnf %d %d\n" % (nv, len(cls)))
        for c in cls:
            fh.write(" ".join(map(str, c)) + " 0\n")
    cmd = ["timeout", str(limit + 15), kissat, "--time=%d" % limit, path]
    t0 = time.time()
    start = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    stdout, _ = p.communicate()
    wall = time.time() - t0
    os.remove(path)
    manifest = os.environ.get("SOLVER_MANIFEST")
    if manifest:  # optional process log: pid, command, start, limit, outcome
        with open(manifest, "a") as fh:
            fh.write("%d\tfour_colour %s: kissat --time=%d\t%s\t%d\trc=%d wall=%.1f\n"
                     % (p.pid, name, limit, start, limit, p.returncode, wall))
    status, model, conflicts, cpu = "UNKNOWN", set(), None, None
    for line in stdout.splitlines():
        if line.startswith("s "):
            status = "UNSAT" if "UNSATISFIABLE" in line else "SAT" if "SATISFIABLE" in line else status
        elif line.startswith("v "):
            model.update(int(t) for t in line[2:].split() if int(t) > 0)
        else:
            m = re.match(r"c\s+conflicts:\s+(\d+)", line)
            if m:
                conflicts = int(m.group(1))
            m = re.match(r"c\s+process-time:.*?([0-9.]+)\s+seconds", line)
            if m:
                cpu = float(m.group(1))
    checked = None
    if status == "SAT":
        col = {}
        for x in sites:
            cs = [c for c in range(r) if v[x, c] in model]
            col[x] = cs[0] if len(cs) == 1 else None
        checked = None not in col.values() and check_colouring(col)
    return {"name": name, "sites": len(sites), "triples": ntr, "r": r, "status": status,
            "conflicts": conflicts, "cpu": cpu, "wall": round(wall, 1), "model_checked": checked,
            "rc": p.returncode}


def core(p, q=64):
    return list(range(1, p + 1)) + list(range(q + 1, 2 * q + 1))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=120)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--kissat", default=shutil.which("kissat") or "/opt/homebrew/bin/kissat")
    ap.add_argument("--rows", default="all", choices=["all", "boundary"])
    args = ap.parse_args()
    B40 = set(range(40, 80)) | set(range(159, 162))
    I161 = set(range(33, 65)) | set(range(129, 162))
    for name, A in (("B40", B40), ("I161", I161)):
        sf = all((x + y) not in A for x in A for y in A if x <= y)
        print("%s: %d sites, sum-free %s, contains 161 %s" % (name, len(A), sf, 161 in A))
    rows = []
    if args.rows == "all":
        rows += [("oracle [1,13] r=3 (expect SAT)", list(range(1, 14)), 3),
                 ("oracle [1,14] r=3 (expect UNSAT)", list(range(1, 15)), 3),
                 ("oracle [1,44] r=4 (expect SAT)", list(range(1, 45)), 4),
                 ("[1,45] (recorded UNSAT 1.16 CPU-s)", list(range(1, 46)), 4),
                 ("[1,161] minus B40 (recorded UNSAT 30.3 s)", sorted(set(range(1, 162)) - B40), 4),
                 ("Core4(32,64) = [1,161] minus I161 (recorded UNSAT 113.0 CPU-s)", core(32), 4),
                 ("Core4(28,64) (recorded UNKNOWN at 30 s)", core(28), 4),
                 ("Core4(24,64) (recorded UNKNOWN at 30 s)", core(24), 4),
                 ("Core4(20,64) (recorded SAT)", core(20), 4),
                 ("Core4(16,64) (recorded SAT)", core(16), 4),
                 ("Core4(12,64) (recorded SAT)", core(12), 4)]
    else:
        rows += [("Core4(21,64) (wf2 compute: SAT)", core(21), 4),
                 ("Core4(22,64) (wf2 compute: UNSAT, 7.79M conflicts)", core(22), 4)]
    assert sorted(set(range(1, 162)) - I161) == core(32)
    print("load average:", os.getloadavg(), "limit:", args.limit, "jobs:", args.jobs, "kissat:", args.kissat)
    tmpdir = tempfile.mkdtemp(prefix="four_colour_")
    try:
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:
            futs = [ex.submit(run, n, s, r, args.limit, args.kissat, tmpdir) for n, s, r in rows]
            for fu in futs:
                res = fu.result()
                print("%-66s sites=%3d triples=%4d %-7s conflicts=%s cpu=%s model_checked=%s" % (
                    res["name"], res["sites"], res["triples"], res["status"], res["conflicts"],
                    res["cpu"], res["model_checked"]), flush=True)
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    print("load average after:", os.getloadavg())


if __name__ == "__main__":
    sys.exit(main())
