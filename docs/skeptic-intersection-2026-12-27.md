# Math Skeptic Audit of the Rule 90 intersection

- **Target** [375-site intersection](../research/rule90-546/intersection.md)
- **Date** 2026-12-27
- **Verdict** CERTIFIED for the stated claims
- **Claims audited** 7 confirmed

## Summary

The Lean declarations cover the closed-form domain for IDs 6 through 39.
The signed-row result explicitly uses the four-colour bound. The claims
do not settle five-colourability of the entire intersection.

## Claim ledger

The source locations refer to [intersection.md](../research/rule90-546/intersection.md).
The theorem names are in `ClassicalSchur.Rule90`. Each row has matching
stated and supported labels.

| ID | Location | Claim | Stated and supported label | Evidence | Verdict |
| --- | --- | --- | --- | --- | --- |
| 1 | Lines 3–6 | Intersection, size, sum count including doubles | PROVEN for the residue formula | `intersection_eq`, `card_D`, `unordered_sum_count` | OK |
| 2 | Lines 29–42 | Eight deletions and exactly two near-word violations | PROVEN | `deletion_card`, `deletion_colourable`, `near_violations` | OK |
| 3 | Lines 44–47 | Every excluded subset contains all eight sites | PROVEN | `requiredSites_of_noFive` | OK |
| 4 | Lines 51–55 | At least 46 changes after any relabelling and 45 on retained sites | PROVEN | `renamed_distance_ge`, `retained_distance_ge` | OK |
| 5 | Lines 57–78 | Sound replay for the exact word | PROVEN | `Radius.check_sound`, `repairTree_checked`, `distance_ge` | OK |
| 6 | Lines 82–106 | At most 95 of 103 sites in two colours | PROVEN conditional on S(4) ≤ 44 | `signedRow_card`, `signedRow_subset`, `signedRow_pair_le` | OK |
| 7 | Lines 110–120 | Sharp threshold 544 for positive-integer maps preserving Schur supports | PROVEN | `supportMap_lower`, `supportMap_threshold` | OK |

## Findings

The branch checker charges a change only when the final colouring differs
at an unfixed site. A packing can repeat a fixed site. Its remaining supports
must be disjoint. Every child needed by a proper colouring occurs in the
checked move list. The generator can choose the splits but cannot bypass
these checks. Regeneration reproduced the tree byte for byte.

## Scope and axiom dependencies

The audit of the 16 principal declarations found only `propext`,
`Classical.choice` and `Quot.sound`. The kernel checks the finite
certificates. The input `NoFour45` in claim 6 is a theorem parameter.
The mapping result allows doubled summands and collapsed supports.
It concerns individual constraints.

Independent checks matched all 34 rows to the formula, the packed numeral
to all 375 digits and the six modular witnesses to their residue words.
The formal proof starts with the formula. The Rule 90 enumeration remains
a separate computational claim.

## Underclaims and label changes

The finite results previously supported by Python now have matching Lean
proofs. The note distinguishes the smaller generated tree from the original
search and records the more general colour-permutation bound.
No unsupported upgrades or outstanding corrections were found.
