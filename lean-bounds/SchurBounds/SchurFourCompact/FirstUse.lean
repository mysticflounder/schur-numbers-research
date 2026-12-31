/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules

/-!
# First-use normalization of a finite colouring

This is the colour-renaming lemma used in Adam McKenna's December 2026
compact formalization of the four-colour Schur upper bound.
-/

namespace ClassicalSchur

open Finset

/-- In first-use form the first colour is `0` if the interval is nonempty.
For `2 ≤ i ≤ N`, the colour `c i` is at most one more than the largest earlier
colour. Indices are shifted by one, so `x < i` stands for the point `x + 1`. -/
def FirstUse {n : ℕ} (c : ℕ → Fin n) (N : ℕ) : Prop :=
  ∀ i < N, (c (i + 1) : ℕ) ≤ (range i).sup fun x => (c (x + 1) : ℕ) + 1

/-- Every colouring is a renaming of a colouring in first-use form on `[1, N]`:
rename each colour, in the order of first use, to the least colour not used
before it. -/
theorem exists_perm_firstUse {n : ℕ} (c : ℕ → Fin n) (N : ℕ) :
    ∃ π : Equiv.Perm (Fin n), FirstUse (π ∘ c) N := by
  induction N with
  | zero => exact ⟨1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨π, hπ⟩ := ih
    set S := (range N).sup fun x => ((π ∘ c) (x + 1) : ℕ) + 1 with hS
    by_cases hv : (π (c (N + 1)) : ℕ) ≤ S
    · refine ⟨π, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hπ i hi
      · exact hv
    · push Not at hv
      have hSn : S < n := lt_trans hv (π (c (N + 1))).isLt
      let u : Fin n := ⟨S, hSn⟩
      -- The colours used on `[1, N]` are below `S`, so the swap fixes them.
      have hlow : ∀ x < N, ((π ∘ c) (x + 1) : ℕ) < S := fun x hx =>
        Nat.lt_of_succ_le (le_sup (f := fun x => ((π ∘ c) (x + 1) : ℕ) + 1) (mem_range.mpr hx))
      have hfix : ∀ x < N, (π.trans (Equiv.swap (π (c (N + 1))) u)) (c (x + 1)) =
          π (c (x + 1)) := by
        intro x hx
        have h := hlow x hx
        simp only [Equiv.trans_apply]
        refine Equiv.swap_apply_of_ne_of_ne (fun he => ?_) (fun he => ?_)
        · have := congrArg Fin.val he
          simp only [Function.comp] at h
          omega
        · have := congrArg Fin.val he
          simp only [Function.comp, u] at h this
          omega
      refine ⟨π.trans (Equiv.swap (π (c (N + 1))) u), fun i hi => ?_⟩
      have hsup : ((range i).sup fun x =>
          (((π.trans (Equiv.swap (π (c (N + 1))) u)) ∘ c) (x + 1) : ℕ) + 1) =
          (range i).sup fun x => ((π ∘ c) (x + 1) : ℕ) + 1 :=
        sup_congr rfl fun x hx => by
          simp only [Function.comp_apply]
          rw [hfix x (by have := mem_range.mp hx; omega)]
      rw [hsup]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · simp only [Function.comp_apply]
        rw [hfix i hi]
        exact hπ i hi
      · simp only [Function.comp_apply, Equiv.trans_apply, Equiv.swap_apply_left]
        exact le_refl _

/-- In first-use order, every colour up to the value at `x` occurs by `x`. -/
theorem FirstUse.exists_eq_of_le {n N x j : ℕ} {c : ℕ → Fin n} (hf : FirstUse c N)
    (hx : 0 < x) (hxN : x ≤ N) (hj : j ≤ (c x : ℕ)) :
    ∃ y, 0 < y ∧ y ≤ x ∧ (c y : ℕ) = j := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases hj.eq_or_lt with h | h
    · exact ⟨x, hx, le_rfl, h.symm⟩
    · obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, by omega⟩
      -- The colour of `i + 1` is at most one more than the colour of a point `z + 1 ≤ i`.
      obtain ⟨z, hz, hzle⟩ := (Finset.le_sup_iff (Nat.zero_lt_of_lt h)).mp (hf i (by omega))
      have hzi := mem_range.mp hz
      obtain ⟨y, hy, hyz, hyj⟩ := ih (z + 1) (by omega) (by omega) (by omega) (by omega)
      exact ⟨y, hy, by omega, hyj⟩

end ClassicalSchur
