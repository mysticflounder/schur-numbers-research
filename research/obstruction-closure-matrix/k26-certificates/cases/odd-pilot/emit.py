"""Translate cert.cpp 20 output into Lean shards. Never trust the generator."""
from pathlib import Path
import sys


def stack_literal(stack):
    return '[' + ','.join('[' + ','.join(f'⟨{a},{b},{n}⟩' for a, b, n in state)
                           + ']' for state in reversed(stack)) + ']'


def emit(path, out, size):
    if size <= 0:
        raise ValueError(size)
    tree = out / 'Terminal710Tree'
    tree.mkdir(parents=True, exist_ok=True)
    stack = [[(1, 271, 7), (2, 272, 4), (275, 545, 10), (274, 544, 4)]]
    start = stack_literal(stack)
    words = []
    cuts = []
    shard = 0
    for line in path.read_text().splitlines():
        op, *args = line.split()
        i, *args = map(int, args)
        if op == 'W':
            p, *limbs = args
            assert i == len(cuts) and p in (0, 1) and len(limbs) == 5
            compressed = sum(x << (64 * j) for j, x in enumerate(limbs))
            bits = sum(1 << (2 * j + p) for j in range(273) if compressed >> j & 1)
            assert bits & ((1 << 273) | 1) == 0 and bits.bit_count() == compressed.bit_count()
            cuts.append((bits << 11) + 2 * bits.bit_count() + p)
            continue
        state = stack.pop()
        if op == 'S':
            assert 0 <= i < len(state)
            a, b, n = state.pop(i)
            w = (b - a) // 2 + 1
            l = w // 2
            m = a + 2 * l
            for k in reversed(range(max(0, n - (w - l)), min(n, l) + 1)):
                stack.append(state + [c for c in [(a, m - 2, k), (m, b, n - k)] if c[2]])
            words.append(i)
        else:
            assert op == 'L' and 0 <= i < len(cuts) and i + 32 < 1024
            words.append(i + 32)
        if len(words) == size or not stack:
            end = stack_literal(stack)
            packed = sum(x << (10 * j) for j, x in enumerate(words))
            (tree / f'S{shard:03}.lean').write_text(f'''import ClassicalSchur.Terminal710Data

namespace ClassicalSchur.Terminal710

def stack{shard} : Stack := {start}
theorem shard{shard} : shard db {len(words)} 0x{packed:x}
    stack{shard} {end} = true := by
  decide +kernel

end ClassicalSchur.Terminal710
''')
            shard += 1
            start, words = end, []
    assert not stack and not words and shard > 0
    db = sum(x << (557 * j) for j, x in enumerate(cuts))
    (out / 'Terminal710Data.lean').write_text(f'''import ClassicalSchur.Terminal710Check

namespace ClassicalSchur.Terminal710

def db : Nat := 0x{db:x}

end ClassicalSchur.Terminal710
''')
    imports = ''.join(f'import ClassicalSchur.Terminal710Tree.S{i:03}\n' for i in range(shard))
    (tree / 'Shards.lean').write_text(imports)
    lines = ''.join(f'  have h := shard_sound hs hk shard{i} h\n' for i in range(shard))
    (tree / 'All.lean').write_text('''import ClassicalSchur.Terminal710Tree.Shards
import ClassicalSchur.Terminal710Run

namespace ClassicalSchur.Terminal710

theorem closed {A : Finset Nat}
    (hs : ∀ {pre suf : List Cell} {c : Cell}, Fits (pre ++ c :: suf) A → maySplit c = true →
      ∃ u ∈ children pre suf c, Fits u A)
    (hk : ∀ i : Nat, i < 1024 → ∀ L : List Cell, Fits L A → kill (entry db i) L = false)
    (hroot : Fits root A) : False := by
  have h : ∃ L ∈ stack0, Fits L A := ⟨root, by simp [stack0, root], hroot⟩
''' + lines + '''  obtain ⟨_, hmem, _⟩ := h
  exact List.not_mem_nil hmem

end ClassicalSchur.Terminal710
''')
    print(f'{shard} shards, {len(cuts)} cuts')


if __name__ == '__main__':
    emit(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]))
