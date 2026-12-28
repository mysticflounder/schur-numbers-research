/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.IntervalAbsorption

/-! The requested fully unconditional absorption identity fails when the
interval itself is not sum-free. Its existing theorem makes the hypotheses
needed for the intended identity explicit. -/

namespace ClassicalSchur.MinedBatch1

open Finset

/-- Merely restricting sites to the lower half does not imply the universal
complementary-pair property or any positive lower bound on the set size. -/
theorem range_only_counterexample :
    ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ 273) ∧ S.card < 8 := by
  exact ⟨∅, by simp, by decide⟩

/-- `[2,4]` contains `2 + 2 = 4`, so no deletion from `{1}` can make the
union sum-free. The natural-number infimum of the empty set is zero. -/
theorem impossible_interval_cost : absorptionCost {1} 2 4 = 0 := by
  unfold absorptionCost
  have h : {k : ℕ | ∃ D ⊆ ({1} : Finset ℕ),
      SumFree (((({1} : Finset ℕ) \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc 2 4) ∧
      D.card = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨D, _, hD, _⟩
    have h2 : 2 ∈ (((({1} : Finset ℕ) \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc 2 4) := by
      right; norm_num
    have h4 : 2 + 2 ∈ (((({1} : Finset ℕ) \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc 2 4) := by
      right; norm_num
    exact hD 2 h2 2 h2 h4
  rw [h]
  simp

/-- The identity asserted without any hypotheses has a concrete counterexample. -/
theorem unconditional_absorption_false :
    absorptionCost {1} 2 4 ≠
      (absorptionForced {1} 2 4).card + matchingNumber (absorptionGraph {1} 2 4) := by
  rw [impossible_interval_cost]
  have hf : (absorptionForced {1} 2 4).card = 1 := by decide
  rw [hf]
  omega

end ClassicalSchur.MinedBatch1
