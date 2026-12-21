"""Generate the terminal-set CNF using python-sat 1.9.dev27.

Variables 1..n denote membership in B. The remaining variables encode the
cardinality constraints and pairs of members witnessing saturation.
"""

import argparse
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool


def encode(n, maximum, high_site):
    pool = IDPool(start_from=n + 1)
    formula = CNF()
    formula.append([n])
    high = list(range(n // 2 + 1, n))
    formula.extend(CardEnc.equals(high, 1, vpool=pool, encoding=EncType.seqcounter).clauses)
    formula.extend(CardEnc.atmost(list(range(1, n + 1)), maximum,
                                  vpool=pool, encoding=EncType.seqcounter).clauses)
    for x in range(1, n + 1):
        for y in range(x, n - x + 1):
            formula.append([-x, -y, -(x + y)])
    for z in range(1, n + 1):
        blocked = [z]
        if 2 * z <= n:
            blocked.append(2 * z)
        pairs = set()
        for a in range(1, n + 1):
            b = z - a
            if a <= b <= n and a != z and b != z:
                pairs.add((a, b))
            b = z + a
            if b <= n and a != z and b != z:
                pairs.add((a, b))
        # Preserve the original integer-tuple iteration order for byte replay.
        for a, b in pairs:
            if a == b:
                blocked.append(a)
            else:
                witness = pool.id()
                formula.append([-witness, a])
                formula.append([-witness, b])
                blocked.append(witness)
        formula.append(blocked)
    formula.append([high_site])
    return formula


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-size", type=int, required=True)
    parser.add_argument("--high-site", type=int, default=544)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not 274 <= args.high_site <= 545:
        parser.error("high-site must be in [274,545]")
    formula = encode(546, args.max_size, args.high_site)
    with args.output.open("w", encoding="ascii", newline="\n") as stream:
        formula.to_fp(stream)
    print(f"{formula.nv} variables; {len(formula.clauses)} clauses; {args.output}")


if __name__ == "__main__":
    main()
