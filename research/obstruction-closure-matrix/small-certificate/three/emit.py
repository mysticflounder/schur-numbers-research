"""Replays the tokens of search.cpp and writes TerminalThreeData546.lean.

Usage: python3 emit.py TOKENS LEAN_DIR
The replay recomputes every test in Python before anything is written.
"""
import sys
from pathlib import Path

import three_tables as T

lo = [T.bounds(i)[0] if i else 0 for i in range(64)]
hi = [T.bounds(i)[1] if i else 0 for i in range(64)]


def cell(i, m):
    return (32 * i + m,) if m else ()


ROOTS = [cell(2, T.M - q) + cell(3, q) for q in range(T.M + 1)]


def tri(m):
    return m * (m - 1) // 2


def price_kill(L):
    spill = 0
    for a, c in enumerate(L):
        i, m = divmod(c, 32)
        spill += T.SPILL[65 * i] * tri(m)
        spill += m * sum(T.SPILL[64 * i + d // 32] * (d % 32) for d in L[a + 1:])
    return all(sum(p[c] for c in L) < g + spill for p, g in zip(T.PRICES, T.GOALS))


def window_kill(a, b, L):
    assert a >= 8
    l, r = 546 * a // 16 + 1, min(545, 546 * b // 16)

    def hit(x, y):
        return x <= r and l <= y

    total = 5
    for p, c in enumerate(L):
        i, m = divmod(c, 32)
        x, y = lo[i], hi[i]
        total += m * (hit(x, y) + hit(546 - y, 546 - x) + hit(2 * x, 2 * y)
                      + hit((x + 1) // 2, y // 2))
        total += tri(m) * (hit(max(0, x - y), y - x) + hit(2 * x, 2 * y))
        for d in L[p + 1:]:
            k, n = divmod(d, 32)
            total += m * n * (hit(max(0, lo[k] - y), hi[k] - x) + hit(x + lo[k], y + hi[k]))
    return total < r + 1 - l


def step(x, stack):
    L = stack.pop()
    op, g = x % 4, x // 4
    if op == 0:
        assert price_kill(L)
    elif op == 1:
        assert window_kill(g % 32, g // 32, L)
    else:
        i, m = divmod(L[g], 32)
        half = (hi[i] - lo[i] + 1) // 2
        assert op == 2 and i < 32
        for k in reversed(range(max(0, m - half), min(m, half) + 1)):
            stack.append(L[:g] + cell(2 * i, k) + cell(2 * i + 1, m - k) + L[g + 1:])


def pack(values, b):
    assert b % 8 == 0 and all(0 <= v < 1 << b for v in values)
    return hex(int.from_bytes(b"".join(v.to_bytes(b // 8, "little") for v in values), "little"))


def main():
    raw = Path(sys.argv[1]).read_bytes()
    tokens = [int.from_bytes(raw[i:i + 3], "little") for i in range(0, len(raw), 3)]
    stack = ROOTS[::-1]
    for x in tokens:
        step(x, stack)
    assert not stack
    out = ['''/-!
# Tables and tokens for three insertions into a 24-site class

Written by `research/obstruction-closure-matrix/small-certificate/three/emit.py`. Entry `i`
of a table is lane `i`, 32 bits wide. The weight, cells and spill table are in
`TerminalData546`. `TerminalThreeTables546` checks the tables.
-/

set_option exponentiation.threshold 100000

namespace ClassicalSchur.TerminalThreeData546
''']
    for b in range(16):
        tilt = [T.price(b, y) if y else 0 for y in range(546)]
        out.append(f"/-- Prices when the leading low site is in `[{17*b+1}, {17*b+17}]`. -/\n"
                   f"def tilt{b} : Nat := {pack(tilt, 32)}\n"
                   f"/-- Largest price of `m` sites in cell `i`, at `32 i + m`. -/\n"
                   f"def price{b} : Nat := {pack(T.PRICES[b], 32)}")
    for name in ("tilt", "price"):
        out.append(f"def {name}Of (b : Nat) : Nat :=\n  match b with\n" + "\n".join(
            f"  | {b if b < 15 else '_'} => {name}{b}" for b in range(16)))
    out.append(f"/-- Largest weight above 273, and up to 136. -/\ndef highMax : Nat := {T.HIGH}\ndef tailMax : Nat := {T.TAIL}")
    out.append(f"/-- Test level for each block. -/\ndef goals : Nat := {pack(T.GOALS, 32)}")
    out.append(f"def tokenCount : Nat := {len(tokens)}\ndef tokens : Nat := {pack(tokens, 24)}")
    out.append("end ClassicalSchur.TerminalThreeData546\n")
    (Path(sys.argv[2]) / "ClassicalSchur" / "TerminalThreeData546.lean").write_text("\n\n".join(out))
    print("tokens", len(tokens), "error", T.E, "high", T.HIGH, "tail", T.TAIL, "leads", T.LEAD)


main()
