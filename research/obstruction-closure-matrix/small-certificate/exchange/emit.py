"""Replays the tokens of search.cpp for one size and writes the Lean shards.

Usage: python3 emit.py TOKENS LEAN_DIR K N SHARD_SIZE
The replay recomputes every test from the cell bounds before anything is written.
"""
import sys
from functools import lru_cache
from pathlib import Path

HEAD = """/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
"""
b = list(map(int, (Path(__file__).parent / "bounds.txt").read_text().split()))
lo, hi = b[::2], b[1::2]
raw = Path(sys.argv[1]).read_bytes()
K, n, size = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
m = K - 1


def hit(l, r, a, b):
    return int(a <= r and l <= b)


@lru_cache(None)
def single(l, r, i):
    a, b = lo[i], hi[i]
    return (hit(l, r, a, b) + hit(l, r, 546 - b, 546 - a) + hit(l, r, 2 * a, 2 * b)
            + hit(l, r, (a + 1) // 2, b // 2))


@lru_cache(None)
def joint(l, r, i, j):
    a, b, c, d = lo[i], hi[i], lo[j], hi[j]
    k = hit(l, r, max(0, c - b), d - a) + hit(l, r, a + c, b + d)
    return 1 if k == 2 and max(c, l + a) > min(d, r - a) else k


def count(l, r, cells):
    t = 0
    for p, (i, u) in enumerate(cells):
        t += u * single(l, r, i) + u * (u - 1) // 2 * joint(l, r, i, i)
        t += u * sum(v * joint(l, r, i, j) for j, v in cells[p + 1:])
    return t


def once(l, r, A):
    return count(l, r, A) < r + 1 - l - (l <= 273 <= r)


def twice(l, r, A, J, v):
    return l >= 274 and count(l, r, A) + count(l, r, J) + 2 * v < 2 * (r + 1 - l)


def cells(*c):
    return tuple((i, u) for i, u in c if u)


def roots():
    for q in range(m + 1):
        for h in range(min(q, n) + 1):
            for s in range(m - q + 1):
                for b in range(min(s, n - h) + 1):
                    if n - h - b <= m - q - s:
                        A = cells((4, s), (5, m - q - s), (3, q))
                        J = cells((4, b), (5, n - h - b), (3, h))
                        if not twice(274, 545, A, J, q - h):
                            yield A, J, q - h


def step(x, stack):
    op, g = x % 4, x // 4
    A, J, v = stack.pop()
    if op < 2:
        l, r = 546 * (g % 64) // 32 + 1, min(545, 546 * (g // 64) // 32)
        assert once(l, r, A) if op == 0 else twice(l, r, A, J, v)
        return
    L = A if op == 2 else J
    i, u = L[g]
    assert i <= 31
    half = (hi[i] + 1 - lo[i]) // 2
    new = []
    for k in range(max(0, u - half), min(u, half) + 1):
        M = L[:g] + cells((2 * i, k), (2 * i + 1, u - k)) + L[g + 1:]
        new.append((M, J, v) if op == 2 else (A, M, v))
    stack.extend(reversed(new))


def show(stack):
    f = lambda L: "[" + ", ".join(str(32 * i + u) for i, u in L) + "]"
    return "[" + ", ".join(f"({f(A)}, {f(J)}, {v})" for A, J, v in reversed(stack)) + "]"


def pack(part):
    return hex(sum(x << (24 * i) for i, x in enumerate(part)) if len(part) < 64
               else int.from_bytes(b"".join(x.to_bytes(3, "little") for x in part), "little"))


tokens = [int.from_bytes(raw[i:i + 3], "little") for i in range(0, len(raw), 3)]
stack = list(roots())[::-1]
start = len(stack)
tree = Path(sys.argv[2]) / "ClassicalSchur" / "TerminalExchangeTree546"
tree.mkdir(exist_ok=True)
count_ = -(-len(tokens) // size)
files, stacks = [], []
prev = "stack0"
stacks.append(f"def stack0 : List State := {show(stack)}")
files.append((f"K{K}Roots", f"""import ClassicalSchur.TerminalExchangeTree546.K{K}Stacks

namespace ClassicalSchur.TerminalExchangeTree546.K{K}
open TerminalExchangeCheck546

theorem roots_eq : eqStates (roots {m} {n}) stack0 = true := by
  decide +kernel

end ClassicalSchur.TerminalExchangeTree546.K{K}
"""))
for k in range(count_):
    part = tokens[k * size:(k + 1) * size]
    for x in part:
        step(x, stack)
    stacks.append(f"def stack{k + 1} : List State := {show(stack)}")
    files.append((f"K{K}S{k:03}", f"""import ClassicalSchur.TerminalExchangeTree546.K{K}Stacks

namespace ClassicalSchur.TerminalExchangeTree546.K{K}
open TerminalExchangeCheck546

theorem shard{k} : shard {len(part)}
    {pack(part)}
    {prev} stack{k + 1} = true := by
  decide +kernel

end ClassicalSchur.TerminalExchangeTree546.K{K}
"""))
    prev = f"stack{k + 1}"
assert not stack
body = "\n".join(stacks)
files.append((f"K{K}Stacks", f"""import ClassicalSchur.TerminalExchangeCheck546

namespace ClassicalSchur.TerminalExchangeTree546.K{K}
open TerminalExchangeCheck546

{body}

end ClassicalSchur.TerminalExchangeTree546.K{K}
"""))
for name, text in files:
    (tree / f"{name}.lean").write_text(HEAD + text)
imports = "\n".join(f"import ClassicalSchur.TerminalExchangeTree546.K{K}S{k:03}" for k in range(count_))
steps = "\n".join(f"  have h := shard_sound hS shard{k} h" for k in range(count_))
(tree / f"K{K}.lean").write_text(HEAD + f"""import ClassicalSchur.TerminalExchangeSound546
import ClassicalSchur.TerminalExchangeTree546.K{K}Roots
{imports}

/-! The shards for {K} members and {n} marked ones, from the starting states to the empty stack. -/

namespace ClassicalSchur.TerminalExchangeTree546.K{K}
open TerminalExchange546 TerminalExchangeSound546

theorem closed {{S J : Finset ℕ}} (hS : Marked S J) (hm : (S.erase 546).card = {m})
    (hn : J.card = {n}) : False := by
  have h := eqStates_spec _ _ roots_eq ▸ roots_alive hS hm hn (by norm_num)
{steps}
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

end ClassicalSchur.TerminalExchangeTree546.K{K}
""")
print("K", K, "roots", start, "tokens", len(tokens), "shards", count_)
