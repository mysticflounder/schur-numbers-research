"""Replay the folded 161-site tests at the minimum split count for T33 and T116.

Each pullback gives a list of tuples whose monochromaticity is not already
forbidden by a single quotient constraint. Conditional on NoFive, a proper
residual colouring must hit every list. The hitting tests below concern
arbitrary sets of tuples. A hitting set need not come from a colouring.
"""

import json
from collections import defaultdict
from itertools import combinations
from math import gcd
from pathlib import Path

BANK = Path(__file__).with_name("large-branch-witnesses546.json")
M = 546
N = 161
TRIPLES = [(x, z - x, z) for z in range(2, N + 1) for x in range(1, z // 2 + 1)]

# Three pairwise disjoint lists per profile, the first uniquely shortest.
# All six steps avoid the centre, so no choice of lift is needed here.
STEPS = {33: (149, 3, 215), 116: (89, 3, 271)}
FIVE = {
    33: [
        (260, 384, 448),
        (270, 288, 528),
        (44, 523, 525),
        (245, 320, 527),
        (91, 483, 518),
    ],
    116: [(110, 250, 406), (312, 468), (39, 105, 480), (39, 93, 492), (35, 91, 490)],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_bank():
    data = json.loads(BANK.read_text())
    bank = {int(k): set(row) for k, row in data["witnesses"].items()}
    require(
        data["N"] == M and sorted(bank) == data["sizes"] and len(bank) == 69, "bank"
    )
    for k, terminal in bank.items():
        require(
            len(terminal) == k and min(terminal) >= 1 and max(terminal) == M, f"T{k}"
        )
        require(
            all(x + y not in terminal for x in terminal for y in terminal), f"T{k} sum"
        )
    for d in (2, 3):
        hits = [min(x for x in terminal if x % d == 0) for terminal in bank.values()]
        require(max(hits) <= M // 2, f"missing lower-half multiple of {d}")
        print(
            f"Lower-half multiples of {d} in all {len(hits)} sets, latest first hit {max(hits)}"
        )
    return bank


def check_thirds_profiles():
    """Check the explicit size-183 terminal sets excluded at minimum splits."""
    sites = set(range(1, M + 1))
    profiles = set()
    for start in range(366, 484, 3):
        for residue in (1, 2):
            terminal = set(range(residue, start, 3)) | set(range(start, M + 1, 3))
            sums = {a + b for a in terminal for b in terminal}
            differences = {a - b for a in terminal for b in terminal if a > b}
            halves = {a // 2 for a in terminal if a % 2 == 0}
            label = (start, residue)
            require(len(terminal) == 183 and M in terminal, f"{label} size or top")
            require(len(terminal & {182, 364}) == 1, f"{label} centre")
            require(terminal.isdisjoint(sums), f"{label} monochromatic sum")
            require(
                sites <= terminal | sums | differences | halves, f"{label} not maximal"
            )
            for d in (1, 2, 3):
                require(
                    any(x % d == 0 and x <= d * N for x in terminal),
                    f"{label} prefix {d}",
                )
            thirds = [x for x in terminal if x % 3 == 0 and x < M]
            require(min(thirds) == start and 3 * min(thirds) > 2 * M, f"{label} triple")
            profiles.add(frozenset(terminal))
    require(len(profiles) == 80, "thirds profiles")
    print(
        f"{len(profiles)} maximal size-183 sets pass all scaled-prefix hits and lack the triple"
    )


def fold(x):
    return min(x % M, -x % M)


def quotient(terminal):
    """Identify available partners except at 182. Name each fibre by its minimum."""
    require(182 not in terminal and 364 not in terminal, "expected two centre sites")
    residual = set(range(1, M)) - terminal
    label = {
        x: min(x, M - x) if M - x in residual and fold(x) != 182 else x
        for x in residual
    }
    require(len(set(label.values())) == 274, "wrong quotient size")
    bans = {
        tuple(sorted({label[x], label[y], label[x + y]}))
        for x in residual
        for y in residual
        if x <= y and x + y in residual
    }
    # The extra split is already required by the ordinary double 182+182.
    require((182, 364) in bans and min(map(len, bans)) == 2, "centre or unary ban")
    lifts = {i: label[i] if i in residual else label[M - i] for i in range(1, 274)}
    return lifts, bans


def pullbacks(lifts):
    """Steps up to sign with no zero among their first 161 multiples."""
    for d in range(1, M // 2 + 1):
        if M // gcd(d, M) <= N:
            continue
        folded = [fold(d * i) for i in range(1, N + 1)]
        for centre in (182, 364) if 182 in folded else (0,):
            yield (d, centre), [0] + [centre if x == 182 else lifts[x] for x in folded]


def lists_for(terminal):
    lifts, bans = quotient(terminal)
    lists = {}
    for key, image in pullbacks(lifts):
        misses = set()
        for x, y, z in TRIPLES:
            q = tuple(sorted({image[x], image[y], image[z]}))
            if q in bans or (
                len(q) == 3 and any(p in bans for p in combinations(q, 2))
            ):
                continue
            misses.add(q)
        lists[key] = misses
    require(len(TRIPLES) == 6480 and len(lists) == 252, "incomplete enumeration")
    return lists


def incidences(lists):
    """A bit per map in cover and a bit per distinct tuple in rows."""
    cover = defaultdict(int)
    for i, row in enumerate(lists):
        for q in row:
            cover[q] |= 1 << i
    index = {q: j for j, q in enumerate(cover)}
    rows = [sum(1 << index[q] for q in row) for row in lists]
    return cover, rows


def four_impossible(pack, cover, rows):
    """Every hit of size at most four must take one tuple from each disjoint
    list. A fourth tuple must belong to every list still unhit.
    """
    require(all(a.isdisjoint(b) for a, b in combinations(pack, 2)), "overlapping lists")
    full = (1 << len(rows)) - 1
    checked = 0
    for x in pack[0]:
        for y in pack[1]:
            todo = full & ~(cover[x] | cover[y])
            for z in pack[2]:
                left = todo & ~cover[z]
                common = -1
                while left and common:
                    bit = left & -left
                    common &= rows[bit.bit_length() - 1]
                    left ^= bit
                # If the three choices hit all maps, common is still -1.
                if common:
                    raise ValueError(f"at most four suffice starting with {(x, y, z)}")
                checked += 1
    return checked


def exact_one_possible(lists, cover):
    """Try a tuple in the first unhit list, never hitting a covered list twice."""
    choices = [{cover[q] for q in row} for row in lists]

    def search(left):
        if not left:
            return True
        i = (left & -left).bit_length() - 1
        return any(search(left ^ mask) for mask in choices[i] if not (mask & ~left))

    return search((1 << len(lists)) - 1)


def replay(k, terminal):
    misses = lists_for(terminal)
    shortest = [key for key, row in misses.items() if len(row) <= 17]
    d = STEPS[k][0]
    require(shortest == [(d, 0)], f"T{k} shortest map")
    best = misses[d, 0]
    binary = sum(len(q) == 2 for q in best)
    ternary = sum(len(q) == 3 for q in best)
    require((binary, ternary) == ((2, 15) if k == 33 else (1, 16)), f"T{k} arities")
    lists = sorted(misses.values(), key=len)
    cover, rows = incidences(lists)
    pack = [misses[step, 0] for step in STEPS[k]]
    checked = four_impossible(pack, cover, rows)
    witness = set(FIVE[k])
    require(
        len(witness) == 5 and all(witness & row for row in lists), f"T{k} five hits"
    )
    require(not exact_one_possible(lists, cover), f"T{k} exactly one per map possible")
    print(
        f"T{k}  {len(lists)} maps, {len(set(rows))} distinct lists, {len(cover)} tuples"
    )
    print(
        f"  Unique minimum at step {d}, {len(best)} tuples ({binary} binary, {ternary} ternary)"
    )
    print(
        f"  {checked} triples of choices checked, minimum hit size 5, no exact one per map"
    )


if __name__ == "__main__":
    bank = read_bank()
    check_thirds_profiles()
    for size in STEPS:
        replay(size, bank[size])
