"""CNF for maximal sum-free subsets of [1,n] containing n.

Primary variable x_i represents membership of i.  Witness variables imply
both members of one blocking pair.  Exactly one witness is not required.
"""
import argparse
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool


def encode(n: int, minimum: int, maximum: int) -> CNF:
    if not (1 <= n and 0 <= minimum <= maximum <= n):
        raise ValueError("require n >= 1 and 0 <= minimum <= maximum <= n")
    pool = IDPool(start_from=n + 1)
    cnf = CNF()
    cnf.append([n])
    variables = list(range(1, n + 1))
    if maximum < n:
        cnf.extend(CardEnc.atmost(variables, maximum, vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
    if minimum > 0:
        cnf.extend(CardEnc.atleast(variables, minimum, vpool=pool,
                                   encoding=EncType.seqcounter).clauses)

    for a in range(1, n + 1):
        for b in range(a, n - a + 1):
            cnf.append([-a, -b, -(a + b)])

    for z in range(1, n + 1):
        cover = [z]
        # Adding z would create z + z = 2z.
        if 2 * z <= n:
            cover.append(2 * z)
        # Two equal old members can sum to the proposed site.
        if z % 2 == 0:
            cover.append(z // 2)
        pairs = []
        # An old pair summing to z, excluding the diagonal above.
        for a in range(1, (z + 1) // 2):
            pairs.append((a, z - a))
        # An old pair whose positive difference is z.  Omit pairs
        # containing z: they cannot witness the insertion of an absent z.
        for a in range(1, n - z + 1):
            if a != z:
                pairs.append((a, a + z))
        for a, b in pairs:
            w = pool.id()
            cnf.extend([[-w, a], [-w, b]])
            cover.append(w)
        cnf.append(cover)
    return cnf


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--min-size", type=int, required=True)
    parser.add_argument("--max-size", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    cnf = encode(args.n, args.min_size, args.max_size)
    with args.output.open("w", encoding="ascii", newline="\n") as out:
        cnf.to_fp(out)
    print(f"variables={cnf.nv} clauses={len(cnf.clauses)} output={args.output}")


if __name__ == "__main__":
    main()
