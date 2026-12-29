"""Integer tables for the three-insertion certificate at 546.

The weight, the cells and the spill table are those of the size-25
certificate (TerminalData546). New are 16 price tables, one for each block of
17 possible selected low free sites. Only the inequalities rechecked in Lean
matter.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tables import E, IDS, N, Q, SPILL, bounds, w  # noqa: E402

M = 23
BLOCKS = [range(17 * b + 1, 17 * b + 18) for b in range(16)]
SHIFT = 8 * Q
HIGH = max(w[274:546])
TAIL = max(w[1:137])


def half(x):
    return w[x // 2] if x % 2 == 0 else 0


def base(y):
    t = 8 * (w[y] + w[N - y] + half(y))
    return t + (4 * w[2 * y] if y < 273 else -4 * w[2 * y])


def charge(b, y):
    return 16 * max((w[abs(x - y)] for x in BLOCKS[b] if y < 2 * x), default=0)


def price(b, y):
    return base(y) + charge(b, y) + SHIFT


LEAD = [16 * max(w[x] + half(x) for x in B) for B in BLOCKS]
GOAL = 8 * (sum(w[1:546]) - w[273]) - 8 * M * M * (Q + E) - 40 * HIGH - 8 * TAIL + M * SHIFT
GOALS = [GOAL - lead for lead in LEAD]
PRICES = []
for b in range(16):
    row = [0] * 2048
    for i in IDS:
        lo, hi = bounds(i)
        best = sorted((price(b, y) for y in range(lo, hi + 1)), reverse=True)
        for m in range(1, 25):
            row[32 * i + m] = sum(best[:m])
    PRICES.append(row)

if __name__ == "__main__":
    print(*GOALS)
    print(*[b for i in range(64) for b in (bounds(i) if i else (0, 0))])
    for t in (*PRICES, SPILL):
        print(*t)
