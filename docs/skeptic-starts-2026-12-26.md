# Math Skeptic Audit of six-colour starts

**CERTIFIED** · 2026-12-26 · 10 claims confirmed. No downgrades, upgrades,
restatements, clarifications or outstanding strengthening candidates.

The target is the starts work in [ClassicalSchur](../lean/ClassicalSchur)
and the two generalized checker lemmas in `UnitImages545` and `FrozenPins545`.
The module names below are relative to that directory. Lean theorem declarations
carry the implicit label PROVEN.

## Summary

**PROVEN.** On proper words of length 545 a single 420-pin test recognizes
the union of the 23 catalogue families. A member determines one normalized
multiplier and one global colour permutation. The catalogue supplies at least
23 components under one-site edits allowing relabelling. The argument leaves
room for other components. A shorter proper prefix of a unit image requires
its own test because the full image can be improper.

## Claim ledger

| ID | Location | Claim | Stated | Supported | Verdict |
|---|---|---|---|---|---|
| 1 | SingleMaskData545.lean L34, SingleMask545.lean L35–68 | The 545-site mask has 420 pins. A match on a proper word gives membership and a viable unit. Every proper member has such a match. | PROVEN | PROVEN | OK |
| 2 | SingleMaskUnique545.lean L60, SingleMask545.lean L70 | Uniqueness for viable placements, hence a unique normalized placement for each proper member. | PROVEN | PROVEN | OK |
| 3 | SingleMask545.lean L79 | A proper word through 546 avoids every placement on the first 545 sites. | PROVEN | PROVEN | OK |
| 4 | PropagatedCore.lean L134–180, L365 | The greatest resisting submask is reachable and is the result of every terminal legal erasure sequence. | PROVEN | PROVEN | OK |
| 5 | PropagatedCore.lean L290–324 | The propagated core contains the ordinary core. Its support and labels up to permutation persist along proper renamed one-site paths on a fixed interval. | PROVEN | PROVEN | OK |
| 6 | PropagatedExample.lean L165–205 | For ABBACCCCCABB the ordinary core is empty and the propagated sites are 1, 2, 3, 4, 5, 6, 8, 11. | PROVEN | PROVEN | OK |
| 7 | SafeOrder.lean L87, L155–281 | Safe projections preserve proper completions. Hub paths attain labelled Hamming distance. Locked pins prevent escape. | PROVEN | PROVEN | OK |
| 8 | SafeOrderCheck545.lean L263–311 | Each catalogue mask describes a whole component in the stated labelled or renamed graph. With pin labels aligned the diameter is at most 243. | PROVEN | PROVEN | OK |
| 9 | DistinctComponents545.lean L44–end | Different indices have no common completion even after independent permutations. The 23 representatives have pairwise disjoint renamed components. | PROVEN | PROVEN | OK |
| 10 | Opening01202.lean L97–114, L179–end | Sharp proper crop lengths from named proper sources under units modulo 546 are 518 for 01202, 541 for 01021 and 540 for 01230. | PROVEN | PROVEN | OK |

## Findings

### Recognition and avoidance

**PROVEN.** The input of `Matches.recognize` includes
`(hw : SchurColoring 545 w) (hu : u ∈ units)`. The check covers all
144 residues coprime to 546. It uses the inverse to pull back known pins,
then tests properness in the original orientation. All successful terminal
branches require one of the 20 listed units. The reverse check includes all
23 masks. For pattern 4 the four extra sites 182, 202, 441 and 524 need
refutations of alternative colours. Checking a target before a contradiction
at multiplier 545 would miss an exclusion. The certificate checks the
contradiction there. The independent review checked one-based pin indexing,
both unit directions and the composition of permutations.

**PROVEN.** Ten colour comparisons on seven sites separate viable units.
Eleven observed sites expose all six colours for each viable placement.
The proof of `placement_unique` needs no properness once viability is assumed.
The 546 exclusion uses the existing fixed-distance obstruction with the
identity permutation.

### Propagation and connectivity

**PROVEN.** Erasing a pin keeps its incident edges in the propagation
problem. The proof of resistance uses a conflict after an alternative pin
is tried. A surviving probe by itself gives no completion guarantee.
The erasure result requires a terminal resisting mask. Renamed paths keep
the domain fixed. The strict example checks both cores separately.

**PROVEN.** The upper bound in `SafeCheck.diameter` reads
`∃ d ≤ 243, EditPath 545 f g d`. Both endpoints complete the same
labelled mask. The checker bounds the number of flexible sites by 122
and accounts for double summands. An independent check replayed the orders
on the 74,256 Schur triples and tested all 253 unordered pairs of masks.
Eight site pairs suffice for the separation check. The representative paths
are in the graph allowing a permutation at each move.

### Crops

**PROVEN.** The openings prescribe equality patterns. Only the cropped
image must remain proper. The source is a proper 545-word in the catalogue.
Each maximum has an exclusion at the next length and an attained witness.
The witness multipliers in the ledger's opening order are 199, 517 and 109.
Independent checks replayed the witness colours, properness and the offsets
between the head and the one-based unit map.

## Lean dependency audit

The wrapped build of `ClassicalSchur` succeeded. A fresh importing process
ran `#print axioms` for 83 public theorems from the 14 added modules and
the four affected checker declarations. One used no axioms, one used
`Classical.choice` and `propext`, and 81 used those two and `Quot.sound`.
No missing declaration, `sorryAx`, native evaluation axiom or project
axiom appeared. The generators in [edit-bound-545](../research/edit-bound-545)
provide data. Lean checks the evidence. The single-mask, opening and order
generators reproduced their corresponding files.

## Scope, wording and underclaims

No unsupported qualifiers or label drift found. The uniqueness and sharpness
statements already include their stronger directions. No exhaustive list of
all 545-words, 229-edit bound, shortest path claim for arbitrary pairs,
or bound on unrestricted five-site openings follows here. The learned
search policy and its experimental comparisons lie outside this audit.

## Required before certification

Nothing outstanding for the ten scoped claims.
