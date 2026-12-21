"""Regenerate and hash-check the CNF, then replay the binary LRAT."""

import argparse
import gzip
import hashlib
import shutil
import subprocess
import tempfile
from pathlib import Path

from generate import generate

CNF_SHA256 = "b8378abfac6db15daecc6cc2087ad9e86c06ab6270aeb68683f7246f1d3fe9b1"
LRAT_SHA256 = "818937e763ec5cb523055c977642edeea2ce55512ade86b6334fd7f270f39e2e"


def extract(source, target, expected):
    digest = hashlib.sha256()
    with gzip.open(source, "rb") as stream, target.open("wb") as out:
        while chunk := stream.read(1024 * 1024):
            digest.update(chunk)
            out.write(chunk)
    if digest.hexdigest() != expected:
        raise SystemExit(f"SHA-256 mismatch for {source.name}: {digest.hexdigest()}")
    print(f"{source.name}: SHA-256 {digest.hexdigest()}", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checker", default="cake_lpr")
    parser.add_argument("--heap-size", type=int, default=4000)
    args = parser.parse_args()
    checker = shutil.which(args.checker)
    if checker is None:
        raise SystemExit(f"checker not found: {args.checker}")
    directory = Path(__file__).resolve().parent
    scratch = directory.parents[2] / "scratch"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="prefix50-replay-", dir=scratch) as tmp:
        cnf, proof = Path(tmp) / "prefix50.cnf", Path(tmp) / "prefix50.lrat"
        extract(directory / "prefix50.cnf.gz", cnf, CNF_SHA256)
        extract(directory / "prefix50.lrat.gz", proof, LRAT_SHA256)
        if generate() != cnf.read_bytes():
            raise SystemExit("regenerated CNF differs from certified bytes")
        print("regenerated CNF matches certified bytes", flush=True)
        result = subprocess.run([checker, f"--CML_HEAP_SIZE={args.heap_size}",
                                 str(cnf), str(proof)],
                                capture_output=True, text=True, check=False)
        if result.returncode != 0 or result.stdout != "s VERIFIED UNSAT\n":
            raise SystemExit(f"checker rejected proof: exit={result.returncode}; "
                             f"stdout={result.stdout!r}; stderr={result.stderr!r}")
        print(result.stdout, end="")


if __name__ == "__main__":
    main()
