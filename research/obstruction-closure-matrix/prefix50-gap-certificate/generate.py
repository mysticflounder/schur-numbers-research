"""Generate the fixed-prefix five-colour gap CNF in its certified order."""

import argparse
from itertools import combinations
from pathlib import Path

WORD = "01020203030104220201040404110313040122420103214202"
GAP = 219


def generate():
    def var(site, colour):
        return 5 * site + colour + 1

    clauses = []
    for site in range(GAP):
        clauses.append([var(site, c) for c in range(5)])
        clauses.extend([[-var(site, c), -var(site, d)]
                        for c, d in combinations(range(5), 2)])
    for colour in range(5):
        for distance in range(1, 51):
            if int(WORD[distance - 1]) == colour:
                clauses.extend([[-var(site, colour), -var(site + distance, colour)]
                                for site in range(GAP - distance)])
    assert len(clauses) == 12084
    text = f"p cnf {5 * GAP} {len(clauses)}\n"
    text += "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses)
    return text.encode("ascii")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_bytes(generate())
