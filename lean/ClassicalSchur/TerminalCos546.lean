/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Intervals

/-! Cosine weights for terminal saturation on the interval from 1 to 546. -/

namespace ClassicalSchur.TerminalCos546

open Finset Real

noncomputable def w (x : ℕ) : ℝ := 1 - Real.cos ((x : ℝ) * (Real.pi / 364))

/-- Doubling the half-step sine turns the cosine sum into a telescoping sum. -/
private theorem telescope (n : ℕ) (t : ℝ) :
    2 * sin (t / 2) * (∑ x ∈ Icc 1 n, cos ((x : ℝ) * t)) =
      sin ((n : ℝ) * t + t / 2) - sin (t / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih, Nat.cast_succ]
    conv_lhs =>
      rw [show (n : ℝ) * t + t / 2 = ((n : ℝ) + 1) * t - t / 2 by ring, sin_sub]
    rw [sin_add]
    ring

/-- At the terminal half-step the estimate `231 * sin u < cos u` suffices. -/
theorem target_strong : (662 : ℝ) < ∑ x ∈ Finset.Icc 1 546, w x := by
  let u := π / 364 / 2
  have hu : 0 < u := by unfold u; positivity
  have hsmall : u < 0.00432 := by unfold u; linarith [pi_lt_d4]
  have hs : 0 < sin u := sin_pos_of_pos_of_lt_pi hu (by unfold u; linarith [pi_pos])
  have hsin : sin u < 0.00432 := (sin_le hu.le).trans_lt hsmall
  have hc : 0.999 < cos u := by
    nlinarith [one_sub_sq_div_two_le_cos (x := u)]
  have he := telescope 546 (π / 364)
  rw [show (546 : ℕ) * (π / 364) + π / 364 / 2 = u + π / 2 + π by
        unfold u; push_cast; ring, sin_add_pi, sin_add_pi_div_two] at he
  generalize hn : (546 : ℕ) = n at he ⊢
  have hbound : (∑ x ∈ Icc (1 : ℕ) n, cos ((x : ℝ) * (π / 364))) < -116 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * sin u by positivity)
    unfold u
    rw [he]
    change -cos u - sin u < 2 * sin u * (-116)
    linarith only [hsin, hc]
  have hcard : ((Icc 1 n).card : ℝ) = 546 := by rw [Nat.card_Icc, ← hn]; norm_num
  simp only [w, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
  linarith only [hbound]

set_option maxRecDepth 4096 in
theorem target : (648.25 : ℝ) < ∑ x ∈ Finset.Icc 1 546, w x :=
  lt_trans (by norm_num : (648.25 : ℝ) < 662) target_strong

/-- A half above the first quarter-period is paid for by the unusable sum with 546. -/
theorem half (x : ℕ) (hx : x ≤ 546) : w (x / 2) ≤ 1 + w (546 + x) := by
  unfold w
  by_cases h : x ≤ 364
  · have hle : ((x / 2 : ℕ) : ℝ) ≤ 182 := by exact_mod_cast (show x / 2 ≤ 182 by omega)
    have hcos : 0 ≤ cos (((x / 2 : ℕ) : ℝ) * (π / 364)) := by
      apply cos_nonneg_of_mem_Icc
      constructor
      · exact le_trans (by linarith [pi_pos] : -(π / 2) ≤ 0) (by positivity)
      · nlinarith [pi_pos]
    linarith [cos_le_one (((546 + x : ℕ) : ℝ) * (π / 364))]
  · have hlow : (364 : ℝ) ≤ x := by exact_mod_cast (show 364 ≤ x by omega)
    have hhigh : (x : ℝ) ≤ 546 := by exact_mod_cast hx
    have hs : 0 ≤ sin ((x : ℝ) * (π / 364) - π) :=
      sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [show ((546 + x : ℕ) : ℝ) * (π / 364) =
          ((x : ℝ) * (π / 364) - π + π / 2) + 2 * π by push_cast; ring,
        cos_add_two_pi, cos_add_pi_div_two]
    linarith [neg_one_le_cos (((x / 2 : ℕ) : ℝ) * (π / 364))]

end ClassicalSchur.TerminalCos546
