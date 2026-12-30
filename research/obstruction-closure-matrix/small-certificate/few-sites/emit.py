"""Replays the tokens of cover.cpp for one number H of low sites and writes the Lean shards.

Usage: python3 emit.py TOKENS LEAN_DIR H SHARD_SIZE ARC_SHARD_SIZE
Unused patterns are dropped, and the most used ones get the highest numbers, where a lane is cheap to read.
"""
import sys
from collections import Counter
from pathlib import Path

raw = Path(sys.argv[1]).read_bytes()
pats = [tuple(map(int, l.split())) for l in Path(sys.argv[1] + ".pat").read_text().splitlines()]
H, size, asize = map(int, sys.argv[3:6])
F = (258, 259, 260, 262, 268)[H]
words = [int.from_bytes(raw[i:i + 4], "little") for i in range(0, len(raw), 4)]
use = Counter(x for x in words if x < 1 << 30)
order = sorted(use, key=lambda p: (use[p], p))
index = {p: i for i, p in enumerate(order)}
assert len(order) < 4095
tokens = [index[x] if x < 1 << 30 else
          4095 + 4096 * (512 * ((x >> 10) & 1023) + (x & 1023)) for x in words]


def arc(m, j, w):
    assert w <= m < 256 and 69 * m < w * F
    return 1 << 272 | sum(1 << d for d in range(272) if w <= j * d % m <= m - w)


masks = [arc(*pats[p]) for p in order]
table = sum(g << (273 * i) for i, g in enumerate(masks))
codes = [m + 256 * j + 65536 * w for m, j, w in (pats[p] for p in order)]


def step(x, stack):
    L = stack.pop()
    if x % 4096 == 4095:
        v, u = x // 4096 % 512, x // 4096 // 512
        assert u < 272 and v < 272 and {1 << u, 1 << v} <= {b for b, _ in L}
        z = 1 << (u + v) | 1 << abs(u - v) | (1 << u // 2 if u == v and u % 2 == 0 else 0)
        z &= (1 << 272) - 2
        M = [(b & ~z, n) for b, n in L]
        if all(b for b, _ in M):
            stack.append(M)
        return
    g, new, pre = masks[x], [], []
    for k, (b, n) in enumerate(L):
        i, o, t = b & g, b & ~g, L[k + 1:]
        if i and o:
            new += [pre + [(i, n - j), (o, j)] + t for j in range(1, n)]
        if o:
            new.append(pre + [(o, n)] + t)
        if not i:
            break
        pre = pre + [(i, n)]
    stack.extend(reversed(new))


def show(stack):
    return "[" + ", ".join("[" + ", ".join(hex(8 * b + n) for b, n in L) + "]" for L in reversed(stack)) + "]"


low, high = (1 << 137) - 2, (1 << 273) - (1 << 137)
root = [c for c in ((low, H), (high, 4 - H)) if c[1]]
stack = [root]
ns = f"ClassicalSchur.TerminalCoverTree546.H{H}"
tree = Path(sys.argv[2]) / "ClassicalSchur" / "TerminalCoverTree546"
tree.mkdir(exist_ok=True)
head = """/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
"""


def write(name, imports, body, ns=ns):
    (tree / f"{name}.lean").write_text(
        head + "".join(f"import ClassicalSchur.{i}\n" for i in imports)
        + f"\nnamespace {ns}\nopen TerminalCoverCheck546\n\n{body}\nend {ns}\n")


stacks = [f"noncomputable def stack0 : List (List Nat) := {show(stack)}"]
shards = range(-(-len(tokens) // size))
for k in shards:
    part = tokens[k * size:(k + 1) * size]
    for x in part:
        step(x, stack)
    stacks.append(f"noncomputable def stack{k + 1} : List (List Nat) := {show(stack)}")
    code = hex(int.from_bytes(b"".join(x.to_bytes(4, "little") for x in part), "little"))
    write(f"H{H}S{k:02}", [f"TerminalCoverTree546.H{H}Data"], f"""theorem shard{k} : shard table {len(part)}
    {code}
    stack{k} stack{k + 1} = true := by
  decide +kernel
""")
assert not stack
arcs = range(-(-len(codes) // asize))
for k in arcs:
    part = codes[k * asize:(k + 1) * asize]
    write(f"H{H}A{k:02}", [f"TerminalCoverTree546.H{H}Data"], f"""def codes{k} : List Nat := {part}

theorem length{k} : codes{k}.length = {len(part)} := by
  decide +kernel

theorem arcs{k} : arcs {F} table codes{k} {k * asize} = true := by
  decide +kernel
""")
write(f"H{H}Data", ["TerminalCoverCheck546"],
      f"/-- {len(codes)} masks of 273 bits. -/\nnoncomputable def table : Nat :=\n  {hex(table)}\n\n" + "\n".join(stacks) + "\n")
steps = "\n".join(f"  have h := shard_sound hD hpos hT shard{k} h" for k in shards)
cases = "\n".join(
    f"  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show {k * asize} ≤ i by omega)\n"
    f"    exact arcs_sound codes{k} {k * asize} arcs{k} k (by rw [length{k}]; omega)"
    for k in arcs)
bounds = " ∨ ".join(f"{k * asize} ≤ i ∧ i < {min(len(codes), (k + 1) * asize)}" for k in arcs)
write(f"H{H}", ["TerminalCoverSound546"] + [f"TerminalCoverTree546.H{H}S{k:02}" for k in shards]
      + [f"TerminalCoverTree546.H{H}A{k:02}" for k in arcs],
      f"""open TerminalCoverSound546

set_option exponentiation.threshold 300 in
/-- Every sum-free choice of {H} entries up to 136 and {4 - H} above lies in an arc. -/
theorem closed {{D : Multiset ℕ}} (hD : Free D) (hpos : ∀ x ∈ D, 1 ≤ x) (hf : Fits {show([root])[1:-1]} D) :
    ∃ i < {len(codes)}, ∀ x ∈ D, (TerminalChecker546.lane table 273 i).testBit x = true := by
  by_contra hn
  push Not at hn
  have hT : Missed table D := by
    intro i
    by_cases hi : i < {len(codes)}
    · obtain ⟨x, hx, h⟩ := hn i hi
      exact ⟨x, hx, Bool.eq_false_iff.mpr h⟩
    · obtain ⟨x, hx, -⟩ := hn 0 (by norm_num)
      refine ⟨x, hx, ?_⟩
      have h0 : table >>> (273 * {len(codes)}) = 0 := by decide +kernel
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show {len(codes)} ≤ i by omega)
      have h2 : TerminalChecker546.lane table 273 ({len(codes)} + t) = 0 := by
        change table >>> (273 * ({len(codes)} + t)) % 2 ^ 273 = 0
        rw [Nat.mul_add, Nat.shiftRight_add, h0, Nat.zero_shiftRight, Nat.zero_mod]
      rw [h2, Nat.zero_testBit]
  have h : Alive D stack0 := ⟨_, List.mem_cons_self, hf⟩
{steps}
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

theorem arc {{i : ℕ}} (hi : i < {len(codes)}) : Arc {F} table i := by
  have h : {bounds} := by omega
  rcases h with {" | ".join(["h"] * len(arcs))}
{cases}
""")
print("H", H, "F", F, "tokens", len(tokens), "patterns", len(codes), "shards", len(shards), "arc shards", len(arcs))
