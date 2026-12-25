"""Generate the finite domain and triple certificates from LockedData545."""

import argparse
import json
from collections import defaultdict
from itertools import product
from math import prod
from pathlib import Path

from modular_families import model, satisfiable
from three_source import patterns

ROOT = Path(__file__).resolve().parents[2]
CATALOGUE = Path(__file__).with_name("modular-families.json")


def make(core):
    domains, _, _ = model(core)
    masks = [sum(1 << i for i, cs in domains.items() if c in cs) for c in range(1, 7)]
    blockers = {}
    rows = defaultdict(list)
    for x in range(1, 546):
        for y in range(x, 546):
            z = (x + y) % 546
            if z == 0:
                continue
            for c in domains[x] & domains[y] & domains[z]:
                rows[c].append((x, y, c - 1))
            if x + y < 546:
                for i in {x, y, z}:
                    fixed = {core[j - 1] for j in {x, y, z} - {i}}
                    if len(fixed) == 1 and 6 not in fixed:
                        blockers[i, next(iter(fixed)) + 1] = x, y
    hints = [
        [
            (i, *blockers[i, c])
            for i, pin in enumerate(core, 1)
            if pin == 6 and c not in domains[i]
        ]
        for c in range(1, 7)
    ]
    return masks, hints, [r for c in sorted(rows) for r in rows[c]]


def lean_list(values):
    return (
        "[\n    "
        + ",\n    ".join(
            ", ".join(map(str, values[n : n + 6])) for n in range(0, len(values), 6)
        )
        + "]"
    )


def small_core(domains, clauses, assumption):
    """Shrink a failed assumption to a small list of ordinary constraints."""
    assert not satisfiable(domains, [q for q, _ in clauses], assumption)
    width = max(1, len(clauses) // 2)
    while width:
        start = 0
        while start < len(clauses):
            trial = clauses[:start] + clauses[start + width :]
            if satisfiable(domains, [q for q, _ in trial], assumption):
                start += width
            else:
                clauses = trial
        width //= 2
    return [q for _, q in clauses]


def projection_trace(actual, rows, catalogue):
    """Choose an elimination order and record changes to each clause list."""
    domains = {i: {c - 1 for c in cs} for i, cs in actual.items() if len(cs) > 1}
    hidden = set(domains) - set(map(int, catalogue["domains"]))
    clauses = {
        frozenset((i, c) for i in (x, y, x + y) if i in domains)
        for x, y, c in rows
        if x + y < 546 and all(c + 1 in actual[i] for i in (x, y, x + y))
    }
    steps = []
    while hidden:
        indexed = defaultdict(list)
        for q in clauses:
            for literal in q:
                indexed[literal].append(q)
        site = min(
            hidden, key=lambda i: (prod(len(indexed[i, c]) for c in domains[i]), i)
        )
        hidden.remove(site)
        incident = [indexed[site, c] for c in sorted(domains[site])]
        before = set(clauses)
        clauses.difference_update(*incident)
        for group in product(*(sorted(rs, key=lambda q: sorted(q)) for rs in incident)):
            new = frozenset((i, c) for q in group for i, c in q if i != site)
            if len(dict(new)) == len(new) and not any(q <= new for q in clauses):
                clauses = {q for q in clauses if not q > new}
                clauses.add(new)
        removed = sorted(sorted(q) for q in before - clauses)
        added = sorted(sorted(q) for q in clauses - before)
        if removed or added:
            steps.append((site, removed, added))
    target = sorted(sorted((i, c - 1) for i, c in q) for q in catalogue["forbid"])
    assert sorted(sorted(q) for q in clauses) == target
    return steps, target


def render(k, core, catalogue):
    masks, hints, rows = make(core)
    domains, ordinary, _ = model(core)
    free = {i: cs for i, cs in domains.items() if len(cs) > 1}
    forbids = [frozenset((i, c) for i in ids) for ids, c, _ in ordinary]
    actual = {
        i: {c for c in cs if satisfiable(free, forbids, [(i, c)])} if i in free else cs
        for i, cs in domains.items()
    }
    narrow = [
        hex(sum(1 << i for i, cs in actual.items() if c in cs)) for c in range(1, 7)
    ]
    keep = [(x, y, c - 1) for x, y, z, c, ids in catalogue["sums"]]
    for x, y, z, c, ids in catalogue["sums"]:
        assert z == (x + y) % 546
        assert ids == sorted(i for i in {x, y, z} if len(actual[i]) > 1)
    ordinary_lits = {}
    assumptions = {((i, c - 1),) for i, cs in free.items() for c in cs - actual[i]}
    keep_set = set(keep)
    for x, y, c in rows:
        clause = tuple((i, c) for i in (x, y, (x + y) % 546) if i in free)
        if x + y < 546:
            ordinary_lits[frozenset(clause)] = clause
        elif (x, y, c) not in keep_set:
            assumptions.add(clause)
    search_domains = {i: {c - 1 for c in cs} for i, cs in free.items()}
    certs = [
        (
            list(q),
            [
                list(clause)
                for clause in small_core(search_domains, list(ordinary_lits.items()), q)
            ],
        )
        for q in sorted(assumptions)
    ]
    trace, bans = projection_trace(actual, rows, catalogue)
    # Bound the amount of trace reduced in each kernel check.
    trace_proof = (
        "  apply checkTrace_of_take_drop 2\n  · decide +kernel\n"
        * len(range(2, len(trace), 2))
        + "  decide +kernel"
    )
    visible = list(map(int, catalogue["domains"]))
    assert all(set(catalogue["domains"][str(i)]) == actual[i] for i in visible)
    return f"""-- Generated by research/edit-bound-545/emit_modular_lean.py
import ClassicalSchur.ModularModel545Projection

namespace ClassicalSchur.Locked545.ModularModel.Row{k}

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def masks : List Nat := {lean_list(list(map(hex, masks)))}
private def hints : List (List Hint) := {lean_list(list(map(lean_list, hints)))}
def rows : List Row := {lean_list(rows)}

theorem domain_checked : domainOK cores[{k - 1}]! masks hints = true := by decide +kernel
theorem rows_checked : allRowsOK masks rows = true := by decide +kernel
theorem window_checked : rows.all rowWindow = true := by decide +kernel

theorem formula {{w : Nat → Fin 6}} (hc : Completes cores[{k - 1}]! w)
    (hp : SchurColoring 545 w) (x y : Nat) :
    ModularPair w x y ↔ 546 < x+y ∧ ∃ c, (x,y,c) ∈ rows ∧ holds w (x,y,c) :=
  modularPair_iff domain_checked rows_checked window_checked hc hp x y

def narrow : List Nat := {lean_list(narrow)}
def keep : List Row := {lean_list(keep)}
private def certs : List Refutation := {lean_list(certs)}

theorem refutations_checked : refutationsOK masks (ordinaryClauses masks rows) certs = true :=
  by decide +kernel
theorem narrow_checked : narrowOK masks narrow certs = true :=
  by decide +kernel
theorem reduced_checked : reducedOK masks certs rows keep = true :=
  by decide +kernel

theorem reduced_formula {{w : Nat → Fin 6}} (hc : Completes cores[{k - 1}]! w)
    (hp : SchurColoring 545 w) (x y : Nat) :
    ModularPair w x y ↔
      ∃ c, (x,y,c) ∈ keep ∧ fires (fun i => (w i).val) (clause narrow (x,y,c)) :=
  formula_of_reduced domain_checked rows_checked window_checked refutations_checked
    narrow_checked reduced_checked hc hp x y

def visible : List Nat := {lean_list(visible)}
def bans : List Clause := {lean_list(bans)}
private def deltas : List Delta := {lean_list(trace)}
private def steps : List ModularProjection545.ProjectionStep :=
  expandTrace narrow (activeClauses narrow rows) deltas

private theorem fixed_checked : fixedOK cores[{k - 1}]! narrow = true := by decide +kernel
private theorem narrow_rows : allRowsOK narrow rows = true := by decide +kernel
private theorem distinct_steps : (steps.map ModularProjection545.ProjectionStep.site).Nodup :=
  by decide +kernel
private theorem trace_checked :
    ModularProjection545.checkTrace (activeClauses narrow rows) steps = true := by
{trace_proof}
private theorem target_checked : sameClauses
    (ModularProjection545.traceResult (activeClauses narrow rows) steps) bans =
    true := by decide +kernel
private theorem visible_checked :
    visibleOK visible (steps.map ModularProjection545.ProjectionStep.site) bans = true :=
  by decide +kernel
private theorem domains_nonempty :
    sites545.all (fun i => !(content narrow i).isEmpty) = true := by decide +kernel

theorem extension (a : Nat → Nat) :
    ((∀ i ∈ visible, a i ∈ content narrow i) ∧ avoids a bans) ↔
    ∃ w : Nat → Fin 6, Completes cores[{k - 1}]! w ∧ SchurColoring 545 w ∧
      ∀ i ∈ visible, (w i).val = a i :=
  catalogue_extension domain_checked narrow_rows window_checked fixed_checked
    refutations_checked narrow_checked distinct_steps trace_checked
    (expandTrace_domains _ _ _) target_checked visible_checked domains_nonempty a

end ClassicalSchur.Locked545.ModularModel.Row{k}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "patterns", nargs="*", type=int, choices=range(1, 24), metavar="PATTERN"
    )
    parser.add_argument(
        "--check", action="store_true", help="compare with the committed Lean files"
    )
    args = parser.parse_args()
    requested = set(args.patterns)
    catalogue = json.loads(CATALOGUE.read_text())
    mismatches = []
    count = 0
    for k, core, _ in patterns():
        if requested and k not in requested:
            continue
        path = ROOT / f"lean/ClassicalSchur/ModularModel545Row{k:02}.lean"
        source = render(k, core, catalogue[str(k)])
        if args.check:
            if not path.is_file() or path.read_text() != source:
                mismatches.append(path.name)
        else:
            path.write_text(source)
        count += 1
    if mismatches:
        parser.exit(1, "Generated Lean differs for " + ", ".join(mismatches) + "\n")
    print(f"{'Checked' if args.check else 'Generated'} {count} Lean certificates.")


if __name__ == "__main__":
    main()
