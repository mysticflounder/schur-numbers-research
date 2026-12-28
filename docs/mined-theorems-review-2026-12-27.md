# Review of the mined theorem files

The numbered candidates below refer to the individual files named in the
request. Batch 3 and batch 4 reuse several numbers. Source descriptions and
novelty claims were checked against the public and private libraries.

| File and candidate | Status after review |
| --- | --- |
| First file 1 | The intended universal-cover theorem is already public. The prose definition using only a range condition fails for the empty set. |
| First file 2 | The existing absorption theorem drops L ≤ U while retaining its other hypotheses. The proposed wholly unconditional equality is false for A = {1}, L = 2, U = 4. |
| First file 3 | The public 15-label theorem requires split-row and lower-bound hypotheses absent from the mined statement. The stronger statement remains unproved here. |
| First file 4 | The odd-modulus matched-support results already exist publicly. |
| Batch 2, 9 | The 545-word and its Schur lower bound are already public. |
| Batch 2, 10 and 12 | **PROVEN in Lean.** Difference colouring gives triangle-free six-colourings on 546 and 539 vertices. |
| Batch 2, 11 | **PROVEN in Lean, conditional on the two stated growth recurrences.** The three numerical bounds follow from those hypotheses. The recurrences are not established by this module. |
| Batch 2, 13 | **PROVEN in Lean, conditional on NoFive.** All six colours occur by 161. |
| Batch 2, 14 | The finite T3(4) exclusion remains outside Lean. |
| Batch 2, 15 | **PROVEN in Lean.** The 537 active slots avoid adjacent sites of the folded-doubling permutation, whose cycles have lengths 89, 89, 89 and 1. |
| Batch 2, 16 | The mined entry conflates F-29 with the separate staircase family at anchor 119794. Neither result is established here. |
| Batch 2, 17 | **PROVEN in Lean, conditional on the supplied ray and no-cover hypotheses.** Positive combinations preserve the additive pullback. The extreme rays are not constructed here. |
| Batch 2, 18 | The unrestricted dimension claim is false. The indicator is additive under the stated residue restriction, and independence from the identity holds with the explicit witnesses in the Lean theorem. |
| Batch 3, 19 | **PROVEN in Lean.** The distance-triangle formulation and colour-class transversal statement are derived under the stated finite-colouring hypotheses. |
| Batch 3, 20 | The general T3 statement for k ≥ 5 remains a conjecture. |
| Batch 3, 21–22 | The 2-SAT projection and cyclic-interval claims require their full statements and proofs. |
| Batch 3, 23 | The full four-colour equality is proved in the private Lean library. A public port requires its dependency chain. |
| Batch 3, 24 | **PROVEN in Lean.** Restriction of the specified first-use subcell preserves its hypotheses. |
| Batch 3, 25 | The five family pullback results already exist in the private library. |
| Batch 3, 26–27 | The claimed least 311 needs a witness at 310. The cited boundary exclusion was not established by the recorded search. |
| Batch 3, 28–31 | These are algorithm or CNF formalization leads, rather than single completed theorem statements. |
| Batch 4, 29–31 | The Rule 90 colourability, universal exclusion and sharpness questions remain open. |
| Batch 4, 32 | **PROVEN in Lean.** The recorded proper 373-site word has exactly three choices at 8 and none at 16. |
| Batch 4, 33 | **PROVEN in Lean.** The two near-words have minimum distance 101 over all colour permutations. |
| Batch 4, 34 | **PROVEN in Lean.** Under fixed labels, changing both sites 8 and 16 costs at least 52 or 58 changes for the respective near-word. |
| Batch 4, 35 | The seven pair deletions were already proved publicly. |
| Batch 4, 36–37 | These are directories of mixed results and conjectures. They do not specify two individual theorems. |

The [new modules](../lean/SchurProofLibrary.lean) state their assumptions
directly. In particular none of these conditional results closes the
remaining inputs for S(6) = 545.

An independent review checked the statements and their source data. It
enumerated the 537 cycles, decoded the three-choice word, verified all 20
blocker packings, and checked all 120 colour permutations for the
distance-101 result. The Lean audit checks the dependencies of the
exported declarations.
