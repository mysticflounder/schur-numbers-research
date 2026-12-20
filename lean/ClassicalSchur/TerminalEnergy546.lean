/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib

/-!
# Cosine bound for the total blocker weight

At any frequency, combining the sum and difference contributions gives
a negative square. This is the analytic replacement for the finite census
in the terminal saturation audit of 19 December 2026.
-/

namespace ClassicalSchur.TerminalEnergy546

noncomputable def weight (t : ℝ) (x : ℕ) : ℝ := 1 - Real.cos ((x : ℝ) * t)

private theorem dist_cos (t : ℝ) (x y : ℕ) :
    Real.cos ((Nat.dist x y : ℝ) * t) = Real.cos ((x : ℝ)*t - (y : ℝ)*t) := by
  rcases le_total y x with h|h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, sub_mul]
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_mul,
        ← neg_sub ((x : ℝ)*t) ((y : ℝ)*t), Real.cos_neg]

theorem pair (t : ℝ) (x y : ℕ) :
    weight t (x+y) + weight t (Nat.dist x y) =
      2 - 2 * Real.cos ((x : ℝ)*t) * Real.cos ((y : ℝ)*t) := by
  unfold weight
  rw [dist_cos, Nat.cast_add, add_mul, Real.cos_add, Real.cos_sub]
  ring

theorem budget (t : ℝ) (A : Finset ℕ) :
    2 * (∑ x ∈ A, weight t x) + 2 * (A.card : ℝ) +
      (∑ x ∈ A, weight t (x+x)) +
      (∑ x ∈ A, ∑ y ∈ A, (weight t (x+y) + weight t (Nat.dist x y))) ≤
    2 * (A.card : ℝ)^2 + 6 * (A.card : ℝ) + 1/2 := by
  let C := ∑ x ∈ A, Real.cos ((x : ℝ)*t)
  have mem : (∑ x ∈ A, weight t x) = (A.card : ℝ) - C := by
    simp [weight, Finset.sum_sub_distrib, C]
  have diag : (∑ x ∈ A, weight t (x+x)) ≤ 2 * (A.card : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ A, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        unfold weight
        linarith [Real.neg_one_le_cos (((x+x : ℕ) : ℝ)*t)]
      _ = _ := by simp [mul_comm]
  have pairs : (∑ x ∈ A, ∑ y ∈ A, (weight t (x+y) + weight t (Nat.dist x y))) =
      2 * (A.card : ℝ)^2 - 2 * C^2 := by
    simp only [pair, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    unfold C
    ring
  rw [mem, pairs]
  nlinarith [sq_nonneg (C + 1/2)]

end ClassicalSchur.TerminalEnergy546
