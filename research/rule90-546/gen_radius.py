"""Generate the Lean certificate excluding repairs of either 375-site word.

Run from the repository root with
uv run --no-project python research/rule90-546/gen_radius.py
Append --second to regenerate the certificate for near-24140.txt.
"""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path

from intersection import check_word, domain

TARGET = Path(__file__).resolve().parents[2] / "lean/ClassicalSchur/Rule90Tree.lean"
SECOND_SHA256 = "474d70d56712f64cdccc2825963f947b56b48c6e9302c95ac8b74320bde16dfa"
MIN_DISTANCE = 46
COLOURS = range(5)
BASE = 1 << 20
# The weights guide the search only. A child needing more changes gets a
# smaller weight. A child already closed by a packing gets weight zero.
WEIGHTS = [10000 * 11**i // 10**i for i in range(MIN_DISTANCE + 1)]


def pack(pending):
    """Prefer singleton supports, then supports meeting fewer others."""
    counts = Counter(x for s in pending for x in s)
    used = set()
    chosen = []
    for s in sorted(pending, key=lambda s: (len(s), sum(counts[x] for x in s))):
        if used.isdisjoint(s):
            chosen.append(pending[s])
            used.update(s)
    return chosen


def encode(edge):
    x, y, _ = edge
    return x + 1024 * y


def build(word, edges, bad):
    # Keep one witness triple per unfixed support of a current violation.
    incident = {x: [] for x in word}
    for e in edges:
        for x in sorted(set(e)):
            incident[x].append((e, tuple(sorted(set(e) - {x}))))

    def children(x, fixed, pending):
        remaining = {s: e for s, e in pending.items() if x not in s}
        result = {c: remaining.copy() for c in COLOURS if c != word[x]}
        for e, others in incident[x]:
            a = others[0]
            c = fixed.get(a, word[a])
            if c == word[x]:
                continue
            if len(others) == 2:
                b = others[1]
                if c != fixed.get(b, word[b]):
                    continue
            support = tuple(y for y in others if y not in fixed)
            result[c][support] = e
        return result

    def visit(fixed, pending):
        if () in pending:
            return encode(pending[()]), []
        needed = MIN_DISTANCE - len(fixed)
        chosen = pack(pending)
        if len(chosen) >= needed:
            return sum(encode(e) << (20 * i) for i, e in enumerate(chosen[:needed]))

        # Compare possible splits by looking ahead one change and packing
        # each child's violations. Ties use the deterministic insertion order.
        costs = {}

        def cost(x):
            if x not in costs:
                costs[x] = sum(
                    WEIGHTS[needed - 1 - k]
                    for child in children(x, fixed, pending).values()
                    if () not in child and (k := len(pack(child))) < needed - 1
                )
            return costs[x]

        split = min(pending, key=lambda s: (sum(cost(x) for x in s), len(s)))
        return encode(pending[split]), [
            visit({**fixed, x: c}, child)
            for x in split
            for c, child in children(x, fixed, pending).items()
        ]

    return visit({}, {tuple(sorted(set(e))): e for e in bad})


def replay(tree, word):
    """Decode the emitted integers and check every branch from first principles."""
    stats = Counter()

    def check(node, fixed):
        stats["nodes"] += 1

        def support(t):
            y, x = divmod(t, 1024)
            assert 1 <= x <= y and x + y <= 544
            sites = {x, y, x + y}
            assert sites <= word.keys()
            assert len({fixed.get(i, word[i]) for i in sites}) == 1
            return sorted(sites - fixed.keys())

        if isinstance(node, int):
            stats["packings"] += 1
            used = set()
            for _ in range(MIN_DISTANCE - len(fixed)):
                node, t = divmod(node, BASE)
                free = support(t)
                assert free and used.isdisjoint(free)
                used.update(free)
                stats["packed triples"] += 1
            assert node == 0
            return

        t, subtrees = node
        cases = [(x, c) for x in support(t) for c in COLOURS if c != word[x]]
        stats["branches" if cases else "contradictions"] += 1
        for (x, c), child in zip(cases, subtrees, strict=True):
            check(child, {**fixed, x: c})

    check(tree, {})
    return stats


def render(tree, indent=2):
    if isinstance(tree, int):
        return f".pack {tree:#x}"
    t, subtrees = tree
    if not subtrees:
        return f".branch {t} []"
    space = " " * (indent + 2)
    body = (",\n" + space).join(render(child, indent + 2) for child in subtrees)
    return f".branch {t} [\n{space}{body}]"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--second", action="store_true", help="Use near-24140.txt")
    args = parser.parse_args()
    text, edges, bad = check_word(domain())
    target, name, source = TARGET, "repairTree", ""
    if args.second:
        target, name = TARGET.with_name("Rule90SecondTree.lean"), "secondTree"
        digits = Path(__file__).with_name("near-24140.txt").read_text().strip()
        text = dict(zip(domain(), digits, strict=True))
        raw = "".join(text.get(i, "-") for i in range(1, 545))
        assert (
            set(digits) == set("01234")
            and sha256(raw.encode()).hexdigest() == SECOND_SHA256
        )
        assert [(x, y, z) for x, y, z in edges if text[x] == text[y] == text[z]] == bad
        packed = sum(int(c) << (3 * x) for x, c in text.items())
        source = f"""/-- Site x starts at bit 3x. Digits come from `research/rule90-546/near-24140.txt`
in increasing order on D, with zeros off D. -/
def secondPacked : ℕ := {packed:#x}

def second (x : ℕ) : Fin 5 :=
  ⟨((secondPacked >>> (3*x)) % 8) % 5, Nat.mod_lt _ (by decide)⟩

"""
    word = {x: int(c) for x, c in text.items()}
    tree = build(word, edges, bad)
    print(replay(tree, word))
    (args.output or target).write_text(f"""/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Radius

/-! Generated by `research/rule90-546/gen_radius.py` from the 375-site word. -/

namespace ClassicalSchur.Rule90

{source}set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def {name} : Cert :=
  {render(tree)}

end ClassicalSchur.Rule90
""")
