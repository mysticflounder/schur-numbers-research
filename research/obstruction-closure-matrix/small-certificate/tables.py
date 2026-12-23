"""Integer tables for the size-25 terminal certificate. One weight, two cuts.

Cells have heap numbers: 2 = [1,272], 3 = [274,545], and i splits into the
halves 2i and 2i+1 down to width 17. A cell with m members has code 32 i + m.
Only the inequalities rechecked in Lean matter; the weight itself is free.
"""
from functools import cache
import math

Q = 10**6
N = 546
THETA = 2 * math.atan2(177, 43680)
w = [Q - round(Q * math.cos(THETA * z)) for z in range(2 * N + 1)]
CUTS = (-1, 0)  # tangent parameter j; the odd-member multiplier is 2


def pair_error():
    """Least E with Q(w(x+y)+w(y-x)) + 2(Q-w x)(Q-w y) <= 2Q(Q+E)."""
    worst = max(Q * (w[x + y] + w[y - x]) + 2 * (Q - w[x]) * (Q - w[y])
                for x in range(1, N) for y in range(x, N))
    return max(0, -((2 * Q * Q - worst) // (2 * Q)))


E = pair_error()


@cache
def bounds(i):
    if i == 1:
        return 1, 545
    if i in (2, 3):
        return (1, 272) if i == 2 else (274, 545)
    lo, hi = bounds(i // 2)
    mid = (lo + hi) // 2
    return (lo, mid) if i % 2 == 0 else (mid + 1, hi)


def price(j, x):
    """Tilted price, shifted by 16 Q so that it is nonnegative."""
    t = 8 * (w[x] + w[N - x]) + (8 * w[x // 2] if x % 2 == 0 else 0)
    t += 4 * w[2 * x] if x < 273 else -4 * w[2 * x]
    return t - 8 * j * (Q - w[x]) + 2 * Q * (x % 2) + 16 * Q


def goal(j):
    total = sum(w[1:546]) - w[273]
    return 8 * total - 4608 * (Q + E) - 2 * j * j * Q + 16 * Q + 384 * Q


IDS = range(2, 64)
PRICES = []
for j in CUTS:
    row = [0] * 2048
    for i in IDS:
        lo, hi = bounds(i)
        best = sorted((price(j, x) for x in range(lo, hi + 1)), reverse=True)
        for m in range(1, 25):
            row[32 * i + m] = sum(best[:m])
    PRICES.append(row)
GOALS = [goal(j) for j in CUTS]

SPILL = [0] * 4096  # 8 times the least weight of a sum above 546
for i in IDS:
    for k in IDS:
        a, b = bounds(i)[0] + bounds(k)[0], bounds(i)[1] + bounds(k)[1]
        if a > N:
            SPILL[64 * i + k] = 8 * min(w[a:b + 1])

BLOCK = [0] * 256  # 8 times the least weight of a sum inside a low block
for a in range(16):
    for b in range(a, 16):
        BLOCK[16 * a + b] = 8 * min(w[2 * (17 * a + 1):2 * 17 * (b + 1) + 1])

if __name__ == "__main__":
    print(*GOALS)
    print(*[b for i in range(64) for b in (bounds(i) if i else (0, 0))])
    for t in (*PRICES, SPILL, BLOCK):
        print(*t)
