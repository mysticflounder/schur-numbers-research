/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.SchurBound
import ClassicalSchur.ColouringRules

/-!
# An upper bound for `S(5)` from the pigeonhole bound for `R_4(3)`

## What is proved

* `schurNumber_le_of_not_coveredBySumFree_Icc`: if `[1, N + 1]` is not covered by `k`
  sumfree sets, then `S(k) ≤ N`.
* `not_coveredBySumFree_Icc_322_five`: `[1, 322]` is not covered by five sumfree sets.
* `schurNumber_five_le_321`: `S(5) ≤ 321`.

`not_coveredBySumFree_Icc_322_five` and `schurNumber_five_le_321` have no hypothesis.
`schurNumber_le_of_not_coveredBySumFree_Icc` is an implication from a covering statement.

## Proof

`triangleRamsey_ramseyBound 4` with `ramseyBound_four` is the pigeonhole bound
`TriangleRamsey 4 66`: every colouring with four colours of the pairs of `66` points has a
monochromatic triangle. The centred-interval theorem
`not_coveredBySumFree_Icc_of_triangleRamsey` at `k = 4`, `r = 66` then says that
`[1, 2 · ((4 + 1) · ⌊(66 − 1)/2⌋ + 1)] = [1, 322]` is not covered by five sumfree sets. A
Schur 5-colouring of `[1, N]` with `N ≥ 322` would give such a cover
(`coveredBySumFree_of_schurColoring`), so `S(5) ≤ 321`.

## Scope

The module `SchurBounds.TriangleRamseyFour62` improves the bound to `301`
by replacing `66` with `62`. Neither proof uses or establishes `S(5) = 160`
(Heule, *Schur Number Five*, AAAI 2018).
-/

namespace ClassicalSchur

/-- If `[1, N + 1]` is not covered by `k` sumfree sets, then `S(k) ≤ N`: a Schur
`k`-colouring of `[1, M]` with `M ≥ N + 1` restricts to a cover of `[1, N + 1]` by `k`
sumfree sets (`coveredBySumFree_of_schurColoring`). -/
theorem schurNumber_le_of_not_coveredBySumFree_Icc {k N : ℕ}
    (h : ¬ CoveredBySumFree (Set.Icc 1 (N + 1)) k) : schurNumber k ≤ N := by
  unfold schurNumber
  refine csSup_le' ?_
  rintro M ⟨c, hc⟩
  by_contra hM
  exact h ((coveredBySumFree_of_schurColoring hc).mono (Set.Icc_subset_Icc le_rfl (by omega)))

/-- `[1, 322]` is not covered by five sumfree sets: the centred-interval theorem
`not_coveredBySumFree_Icc_of_triangleRamsey` at `k = 4`, `r = 66`, with the pigeonhole bound
`TriangleRamsey 4 66` (`triangleRamsey_ramseyBound`, `ramseyBound_four`). Here
`2 · ((4 + 1) · ⌊(66 − 1)/2⌋ + 1) = 322`. -/
theorem not_coveredBySumFree_Icc_322_five : ¬ CoveredBySumFree (Set.Icc 1 322) 5 := by
  have h66 : TriangleRamsey 4 66 := by
    have h := triangleRamsey_ramseyBound 4
    rwa [ramseyBound_four] at h
  exact not_coveredBySumFree_Icc_of_triangleRamsey h66

/-- **`S(5) ≤ 321`**, with no hypothesis: `[1, 322]` is not covered by five sumfree sets
(`not_coveredBySumFree_Icc_322_five`). This is an upper bound and not the value of `S(5)`;
see the module docstring. -/
theorem schurNumber_five_le_321 : schurNumber 5 ≤ 321 :=
  schurNumber_le_of_not_coveredBySumFree_Icc not_coveredBySumFree_Icc_322_five

end ClassicalSchur
