"""Check digests and replay the binary LRAT proof with cake_lpr."""

import argparse
import gzip
import hashlib
import importlib.metadata
import json
import shutil
import subprocess
import tempfile
from pathlib import Path


def extract_checked(source, target, expected):
    digest = hashlib.sha256()
    with gzip.open(source, "rb") as compressed, target.open("wb") as plain:
        while chunk := compressed.read(1024 * 1024):
            digest.update(chunk)
            plain.write(chunk)
    actual = digest.hexdigest()
    if actual != expected:
        raise SystemExit(f"SHA-256 mismatch for {source.name}: {actual}")
    print(f"{source.name}: decompressed SHA-256 {actual}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checker", default="cake_lpr")
    parser.add_argument("--heap-size", type=int, default=4000)
    parser.add_argument("--case", choices=["544", "540", "542", "543", "all"], default="544")
    args = parser.parse_args()
    checker = shutil.which(args.checker)
    if checker is None:
        raise SystemExit(f"checker not found: {args.checker}")
    directory = Path(__file__).resolve().parent
    manifest = json.loads((directory / "manifest.json").read_text())
    scratch = directory.parents[2] / "scratch"
    scratch.mkdir(exist_ok=True)
    cases = ["544", "540", "542", "543"] if args.case == "all" else [args.case]
    if any(case != "544" for case in cases):
        try:
            version = importlib.metadata.version("python-sat")
        except importlib.metadata.PackageNotFoundError:
            raise SystemExit("pilot replay requires python-sat==1.9.dev27")
        if version != "1.9.dev27":
            raise SystemExit(f"pilot replay requires python-sat==1.9.dev27; found {version}")
        from generate import encode
    with tempfile.TemporaryDirectory(prefix="high544-replay-", dir=scratch) as tmp:
        cnf, proof = Path(tmp) / "case.cnf", Path(tmp) / "proof.lrat"
        for case in cases:
            entry = manifest if case == "544" else manifest["pilots"][case]
            if case == "544":
                extract_checked(directory / entry["cnf_file"], cnf, entry["cnf_sha256"])
            else:
                formula = encode(546, 26, int(case))
                with cnf.open("w", encoding="ascii", newline="\n") as stream:
                    formula.to_fp(stream)
                with cnf.open("rb") as stream:
                    digest = hashlib.file_digest(stream, "sha256").hexdigest()
                if digest != entry["cnf_sha256"]:
                    raise SystemExit(f"case {case} CNF SHA-256 mismatch: {digest}")
                print(f"case {case}: regenerated CNF SHA-256 {digest}")
            extract_checked(directory / entry["proof_file"], proof, entry["proof_sha256"])
            result = subprocess.run([checker, f"--CML_HEAP_SIZE={args.heap_size}",
                                     str(cnf), str(proof)],
                                    capture_output=True, text=True, check=False)
            if result.returncode != 0 or result.stdout.strip() != "s VERIFIED UNSAT":
                raise SystemExit(f"case {case} checker rejected proof: exit {result.returncode}; "
                                 f"stdout={result.stdout!r}; stderr={result.stderr!r}")
            print(f"case {case}: {result.stdout.strip()}")


if __name__ == "__main__":
    main()
