/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalWeight546
import ClassicalSchur.TerminalEnergy546
import ClassicalSchur.TerminalCos546

/-! # The cost of leaving sites uncovered by a terminal subset -/

namespace ClassicalSchur.TerminalSlack546

open TerminalCos546

private theorem size (k p : ℕ) {s t : ℝ} (hk : k ≤ 24)
    (hs : 662 < s) (ht : t ≤ 2 * p)
    (h : 2*s ≤ 2*t + (2*(k : ℝ)^2 + 6*k + 1/2)) : 7 ≤ p := by
  by_contra hp
  have h₁ : (k : ℝ) ≤ 24 := by exact_mod_cast hk
  have h₂ : (p : ℝ) ≤ 6 := by exact_mod_cast (show p ≤ 6 by omega)
  have : (0 : ℝ) ≤ k := by positivity
  nlinarith

theorem w_le (x : ℕ) : w x ≤ 2 := by
  unfold w
  linarith [Real.neg_one_le_cos ((x : ℝ) * (Real.pi / 364))]

set_option maxRecDepth 4096 in
theorem seven (A P : Finset ℕ) (hk : A.card ≤ 24)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 546) (h546 : 546 ∈ A)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ P ∨ z ∈ A ∨
      (∃ a ∈ A, ∃ b ∈ A, a + b = z) ∨ (∃ a ∈ A, ∃ b ∈ A, a + z = b) ∨ 2*z ∈ A) :
    7 ≤ P.card := by
  have h := TerminalWeight546.cover_missing w
    (fun n => sub_nonneg.mpr (Real.cos_le_one _)) (by simp [w])
    half A hA h546 P hcover
  have ht : (∑ x ∈ P, w x) ≤ 2 * P.card := by
    calc
      _ ≤ ∑ _x ∈ P, (2 : ℝ) := Finset.sum_le_sum fun x _ => w_le x
      _ = _ := by simp [mul_comm]
  exact size _ _ hk target_strong ht
    (h.trans (add_le_add le_rfl (TerminalEnergy546.budget (Real.pi / 364) A)))

/-- The contribution from members and ordered pairs after completing the square. -/
theorem energy (B : Finset ℕ) (hk : B.card = 24) :
    2 * (∑ x ∈ B, w x) +
      (∑ x ∈ B, ∑ y ∈ B, (w (x+y) + w (Nat.dist x y))) ≤ 1200.5 := by
  let C := ∑ x ∈ B, Real.cos ((x : ℝ)*(Real.pi/364))
  have mem : (∑ x ∈ B, w x) = 24 - C := by
    simp [w, Finset.sum_sub_distrib, C, hk]
  have pairs : (∑ x ∈ B, ∑ y ∈ B, (w (x+y) + w (Nat.dist x y))) =
      2 * 24^2 - 2 * C^2 := by
    change (∑ x ∈ B, ∑ y ∈ B, (TerminalEnergy546.weight (Real.pi/364) (x+y) +
      TerminalEnergy546.weight (Real.pi/364) (Nat.dist x y))) = _
    simp only [TerminalEnergy546.pair, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hk]
    unfold C
    push_cast
    ring
  rw [mem, pairs]
  nlinarith [sq_nonneg (C + 1/2)]

end ClassicalSchur.TerminalSlack546
