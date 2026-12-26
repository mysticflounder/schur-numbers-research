"""Emit 10-bit sharded Lean certificates for the checked q=7 and q=13 trees.

The emitted Lean kernels check every shard and witness; this translator is
not part of the trusted proof. Run from the repository root.
"""
from pathlib import Path
import sys

q = int(sys.argv[1])
assert q in (7, 13)
base = Path(__file__).resolve().parent
lean = Path("lean/ClassicalSchur")
name = f"TerminalK26OtherQ{q}"

# Reuse the already checked small-profile proof template, then replace its
# monolithic shard with imported, independently kernel-checked shards.
source = (base / "emit_small.py").read_text().replace(
    "assert q in [1,2,3,4,5,6]", "assert q in [7,13]"
)
template = base / "emit_small.py"
exec(compile(source, str(template), "exec"), {"__name__": "__main__", "__file__": str(template)})
module = lean / f"{name}.lean"
text = module.read_text()
data_start = text.index("def db1 : Nat := ")
check_start = text.index("theorem checked1", data_start)
shard_start = text.index("theorem shard1", check_start)
quota_start = text.index("theorem quota_le_q1", shard_start)
closed_start = text.index("theorem closed1", quota_start)
main_start = text.index(f"theorem noCoveredQ{q}", closed_start)
db_definition = text[data_start:check_start].replace("db1", "db")
text = (text[:data_start] + text[check_start:shard_start] + text[quota_start:closed_start]
        + text[main_start:])
text = (text.replace("import ClassicalSchur.TerminalNo710",
                     f"import ClassicalSchur.TerminalNo710\nimport ClassicalSchur.{name}Tree.All")
        .replace("db1", "db").replace("refine closed1", "refine closed"))
module.write_text(text)

tree = lean / f"{name}Tree"
tree.mkdir(parents=True, exist_ok=True)
root = [(1, 271, 19-q), (2, 272, 6), (275, 545, q)]

def literal(stack):
    return "[" + ",".join("[" + ",".join(f"⟨{a},{b},{n}⟩" for a, b, n in state)
                          + "]" for state in reversed(stack)) + "]"

stack, start, words, count, cuts = [root.copy()], literal([root]), [], 0, 0
for line in (base / f"q{q}.tree").read_text().splitlines():
    op, *args = line.split()
    i, *args = map(int, args)
    if op == "W":
        assert i == cuts
        cuts += 1
        continue
    state = stack.pop()
    if op == "S":
        assert 0 <= i < len(state)
        a, b, n = state.pop(i)
        width = (b-a)//2+1
        left = width//2
        m = a+2*left
        for k in reversed(range(max(0, n-(width-left)), min(n, left)+1)):
            stack.append(state + [c for c in [(a,m-2,k),(m,b,n-k)] if c[2]])
        words.append(i)
    else:
        assert op == "L" and 0 <= i < cuts and i+32 < 1024
        words.append(i+32)
    if len(words) == 4000 or not stack:
        end = literal(stack)
        packed = sum(x << (10*j) for j,x in enumerate(words))
        (tree / f"S{count:03}.lean").write_text(f'''import ClassicalSchur.{name}Data

namespace ClassicalSchur.{name}
open ClassicalSchur.Terminal710
def stack{count} : Stack := {start}
theorem shard{count} : shard db {len(words)} 0x{packed:x} stack{count} {end} = true := by
  decide +kernel
end ClassicalSchur.{name}
''')
        count += 1
        start, words = end, []
assert not stack and not words
(lean / f"{name}Data.lean").write_text(f'''import ClassicalSchur.Terminal710Check
namespace ClassicalSchur.{name}
open ClassicalSchur.Terminal710
def root : List Cell := {literal([root])[1:-1]}
{db_definition}end ClassicalSchur.{name}
''')
imports = "".join(f"import ClassicalSchur.{name}Tree.S{i:03}\n" for i in range(count))
(tree / "Shards.lean").write_text(imports)
steps = "".join(f"  have h := shard_sound hs hk shard{i} h\n" for i in range(count))
(tree / "All.lean").write_text(f'''import ClassicalSchur.{name}Tree.Shards
import ClassicalSchur.Terminal710Run
namespace ClassicalSchur.{name}
open ClassicalSchur.Terminal710
theorem closed {{A : Finset Nat}}
    (hs : ∀ {{pre suf : List Cell}} {{c : Cell}}, Fits (pre ++ c :: suf) A → maySplit c = true →
      ∃ u ∈ children pre suf c, Fits u A)
    (hk : ∀ i : Nat, i < 1024 → ∀ L : List Cell, Fits L A → kill (entry db i) L = false)
    (hroot : Fits root A) : False := by
  have h : ∃ L ∈ stack0, Fits L A := ⟨root, by simp [stack0, root], hroot⟩
{steps}  obtain ⟨_, hmem, _⟩ := h
  exact List.not_mem_nil hmem
end ClassicalSchur.{name}
''')
print(f"q={q}: {count} shards, {cuts} masks")
