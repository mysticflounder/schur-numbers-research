"""Replays the tokens of search.cpp and writes the Lean data and shards.

Usage: python3 emit.py TOKENS LEAN_DIR TOKENS_PER_SHARD [MAX_SHARDS]
The replay recomputes every test in Python before anything is written.
"""
import sys
from pathlib import Path

import tables as T

lo = [T.bounds(i)[0] if i else 0 for i in range(64)]
hi = [T.bounds(i)[1] if i else 0 for i in range(64)]
ROOTS = [((*((64 + 24 - q,) if q < 24 else ()), 96 + q), 0) for q in range(1, 25)]


def tri(m):
    return m * (m - 1) // 2


def price_kill(j, L, ch):
    total = sum(T.PRICES[j][c] for c in L)
    spill = 0
    for a, c in enumerate(L):
        i, m = divmod(c, 32)
        spill += T.SPILL[65 * i] * tri(m)
        spill += m * sum(T.SPILL[64 * i + d // 32] * (d % 32) for d in L[a + 1:])
    return total < T.GOALS[j] + spill + ch


def window_kill(a, b, L):
    l, r = 546 * a // 16 + 1, min(545, 546 * b // 16)

    def hit(x, y):
        return x <= r and l <= y

    total = 0
    for p, c in enumerate(L):
        i, m = divmod(c, 32)
        x, y = lo[i], hi[i]
        total += m * (hit(x, y) + hit(546 - y, 546 - x) + hit(2 * x, 2 * y)
                      + hit((x + 1) // 2, y // 2))
        total += tri(m) * (hit(max(0, x - y), y - x) + hit(2 * x, 2 * y))
        for d in L[p + 1:]:
            k, n = divmod(d, 32)
            total += m * n * (hit(max(0, lo[k] - y), hi[k] - x) + hit(x + lo[k], y + hi[k]))
    return total < r + 1 - l - (l <= 273 <= r)


def repeat(L, p, n, r, s):
    S = L[p:p + n]
    a = [lo[c // 32] + j for c in S for j in range(c % 32)]
    b = [hi[c // 32] + 1 - c % 32 + j for c in S for j in range(c % 32)][::-1]
    m = len(a)
    close = r * m - r * (r + 1) // 2
    span = sum(max(0, b[t] - a[t]) * max(0, min(r, m - 1 - t) - t) for t in range(m))
    d = max(0, close - s * (s - 1))
    assert r < m and hi[S[-1] // 32] <= 272 and span < tri(d) + close
    return s * T.BLOCK[16 * ((lo[S[0] // 32] - 1) // 17) + (hi[S[-1] // 32] - 1) // 17]


def cell(i, m):
    return (32 * i + m,) if m else ()


def step(x, stack):
    L, ch = stack.pop()
    op, g = x % 4, x // 4
    if op == 0:
        assert price_kill(g, L, ch)
    elif op == 1:
        assert window_kill(g % 32, g // 32, L)
    elif op == 2:
        i, m = divmod(L[g], 32)
        half = (hi[i] - lo[i] + 1) // 2
        assert i < 32
        for k in reversed(range(max(0, m - half), min(m, half) + 1)):
            stack.append((L[:g] + cell(2 * i, k) + cell(2 * i + 1, m - k) + L[g + 1:], ch))
    else:
        stack.append((L, repeat(L, g % 32, g // 32 % 32, g // 1024 % 32, g // 32768)))


def pack(values, b):
    assert all(0 <= v < 1 << b for v in values)
    return hex(int.from_bytes(b"".join(v.to_bytes(b // 8, "little") for v in values), "little")
               if b % 8 == 0 else sum(v << b * i for i, v in enumerate(values)))


def show(stack):
    return "[" + ", ".join(f"([{', '.join(map(str, L))}], {c})" for L, c in reversed(stack)) + "]"


HEADER = '''/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
'''

DATA = HEADER + f'''/-!
# Tables for the size-25 terminal certificate

Written by `research/obstruction-closure-matrix/small-certificate/emit.py`. Entry `i` of
a table is lane `i` of the stated width. `TerminalTables546` checks them.
-/

set_option exponentiation.threshold 100000

namespace ClassicalSchur.TerminalData546

/-- Weights at 0 to 1092, 24 bits. -/
def weightTable : Nat := {pack(T.w, 24)}
/-- First and last site of each cell, 10 bits. -/
def loTable : Nat := {pack(lo, 10)}
def hiTable : Nat := {pack(hi, 10)}
/-- Largest shifted price of `m` sites in cell `i`, at `32 i + m`, 32 bits. -/
def priceTable0 : Nat := {pack(T.PRICES[0], 32)}
def priceTable1 : Nat := {pack(T.PRICES[1], 32)}
/-- The shifted prices themselves, 32 bits. -/
def tiltTable0 : Nat := {pack([T.price(-1, x) if x else 0 for x in range(546)], 32)}
def tiltTable1 : Nat := {pack([T.price(0, x) if x else 0 for x in range(546)], 32)}
def goal0 : Nat := {T.GOALS[0]}
def goal1 : Nat := {T.GOALS[1]}
/-- Eight times the least weight of a sum above 546, at `64 i + j`, 24 bits. -/
def spillTable : Nat := {pack(T.SPILL, 24)}
/-- Eight times the least weight of a low block sum, at `16 a + b`, 24 bits. -/
def blockTable : Nat := {pack(T.BLOCK, 24)}

end ClassicalSchur.TerminalData546
'''


def main():
    raw = Path(sys.argv[1]).read_bytes()
    out, size = Path(sys.argv[2]) / "ClassicalSchur", int(sys.argv[3])
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9
    (out / "TerminalData546.lean").write_text(DATA)
    tree = out / "TerminalTree546"
    tree.mkdir(exist_ok=True)
    tokens = [int.from_bytes(raw[i:i + 3], "little") for i in range(0, len(raw), 3)]
    stack = ROOTS[::-1]
    count = -(-len(tokens) // size)
    for k in range(min(count, limit)):
        part = tokens[k * size:(k + 1) * size]
        before = show(stack)
        for x in part:
            step(x, stack)
        (tree / f"S{k:03}.lean").write_text(HEADER + f'''import ClassicalSchur.TerminalChecker546

namespace ClassicalSchur.TerminalTree546
open TerminalChecker546

def stack{k} : List State := {before}
theorem shard{k} : shard {len(part)}
    {pack(part, 24)}
    stack{k} {show(stack)} = true := by
  decide +kernel

end ClassicalSchur.TerminalTree546
''')
    assert limit < count or not stack
    if limit >= count:
        steps = "\n".join(f"  have h := shard_sound hA shard{k} h" for k in range(count))
        imports = "\n".join(f"import ClassicalSchur.TerminalTree546.S{k:03}" for k in range(count))
        (tree / "All.lean").write_text(HEADER + f'''import ClassicalSchur.TerminalRun546
{imports}

/-! The shards in order, from the 24 root states to the empty stack. -/

namespace ClassicalSchur.TerminalTree546
open TerminalInequality546 TerminalRun546

theorem closed {{A : Finset ℕ}} (hA : Good A) (h : Live A stack0) : False := by
{steps}
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

end ClassicalSchur.TerminalTree546
''')
    print("shards", count, "tokens", len(tokens), "open", len(stack))


main()
