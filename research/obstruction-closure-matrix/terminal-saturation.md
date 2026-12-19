# Terminal saturation and higher-row reduction

## Status

This is a draft Lean development. The pinned toolchain was not available in the
authoring environment, so none of the new Lean declarations is claimed to have
passed a kernel build. The default-library import and the explicit comparator
axiom audit are wired up for CI. No new axioms or placeholders are introduced.
The size-25 numerical result remains a separate reproducible computation, not
a theorem in Lean yet.

## Proposed Lean results

- `TerminalSaturation546.proper_put`: the three blocker conditions cover
  all possible new monochromatic triples, including doubled summands.
- `saturate_list`: one pass suffices because blockers remain valid under
  additions to the chosen class.
- `terminal_representative`: the terminal class and all original split
  labels are preserved or enlarged.
- `centre364_anchor`: if neither central site is terminal, saturation
  supplies a smaller terminal anchor a in [1,181] excluding 91, with
  at least one of 364-a and 364+a in the terminal class.
- `terminal_capacity`: if the terminal class has k sites, then
  546 ≤ k(k+1). The sum contribution uses only the k−1 sites of the terminal class other than 546; gaps and halves use its
  entire population. Thus k≥23.
- `exists_saturated_ge_22`: there is a saturated representative with at
  least 22 splits. This is a representative bound, not a restriction on
  every original word. `no_proper_of_saturated_exclusion` makes the reduced
  domain sufficient for the full upper-bound obligation.
- `ordered_representative` and `exists_ordered_saturated_ge_22`: saturate
  the remaining colours in an arbitrary distinct order, without editing
  earlier colours. Terminal-induced splits remain, but other splits may
  disappear.
- `interval_capacity`: for any target set D inside [1,546] and any bucket
  cover of the terminal class, D cardinality is bounded by the interval
  capacities for member sites, halves, unordered sums, positive gaps and
  cross-bucket pairs. Overlapping buckets or duplicate blockers can only
  increase the capacity, so the inequality is necessary.

## Numerical refinement

Run from the repository root:

    python3 research/obstruction-closure-matrix/check_terminal_capacity.py

The script enumerates count vectors, filters them using interval coverage
inequalities and refines surviving vectors by bisecting each source interval.
The partitions are nested because the endpoints are floors of 545i/m.
The singleton {546} is kept separate. Every tested target mask excludes 546.
The necessary inequality overcounts possible blockers, never undercounts them.

| Terminal size | Regions | Profiles before | After |
|---|---:|---:|---:|
| 23 | 4 | 2300 | 1 |
| 23 | 8 | 360 | 0 |
| 24 | 4 | 2600 | 316 |
| 24 | 8 | 255646 | 37 |
| 24 | 16 | 80292 | 0 |

Together with the global bound, the replay yields k≥25, hence at least
24 split pairs in a representative. The generic interval inequality, concrete 4/8/16 bucket coverage, population totals,
and parent/child count identities are proposed in Lean. The remaining step is to
connect those profiles to the finite numeric enumeration and certify its output in the kernel. The script does not supply an axiom or
close the S(6) upper-bound goal.

## SAT grouping

The smaller member a of a blocker at 364 must lie in [1,181] other than 91:
the potential partners are 364±a, with a=91 impossible because 273 cannot
be terminal and 91+455=546. Given terminal literals x_t, the branch selector
is x_a and (x_(364-a) or x_(364+a)). For disjoint branches choose the least
such a and forbid the earlier selectors. There are 180 possible anchors,
independent of terminal population. The earlier exact 3/4 noncentral-site
census of 299152 candidates was compressed to 180 anchor groups, not a
demonstrated 1662-fold runtime improvement. In the saturated search these
small populations are unnecessary. Ordered saturation supplies additional
blocker constraints in the remaining colours.

## Validation to complete

- Build the smallest affected targets under Lean v4.37.0:
  `cd lean && lake build ClassicalSchur.TerminalSaturation546 ClassicalSchur.TerminalCapacity546 ClassicalSchur.TerminalIntervalCapacity546`.
- Inspect warnings and run the whole-library axiom audit.
- Connect the concrete histogram counts to the finite enumeration and certify its checks.
- Benchmark incremental SAT; no SAT exclusion or CPU speedup is claimed here.
