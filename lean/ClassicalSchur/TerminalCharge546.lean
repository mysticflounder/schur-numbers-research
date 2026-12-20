/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib
import ClassicalSchur.TerminalCos546

/-! Charges for individual blockers and the insertion sites assigned to them.
See `research/obstruction-closure-matrix/two-insertions.md`. -/

namespace ClassicalSchur.TerminalCharge546

open Real TerminalCos546

noncomputable def f (b : ℕ) : ℝ :=
  w (b + b) / 2 + w (b / 2) - w (546 + b) -
    (if 273 < b ∧ b < 546 then w (b + b) else 0) / 2

private noncomputable def angle (b : ℕ) : ℝ := (b : ℝ) * (π / 364)

private theorem angle_mono : Monotone angle := by
  intro x y h
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity : 0 ≤ π / 364)

private theorem angle_nonneg (b : ℕ) : 0 ≤ angle b := by unfold angle; positivity

private theorem angle_upper {x n : ℕ} (hx : x ≤ n) :
    angle x ≤ (n : ℝ) * (π / 364) := angle_mono hx

private theorem angle_lower {x n : ℕ} (hx : n ≤ x) :
    (n : ℝ) * (π / 364) ≤ angle x := angle_mono hx

private noncomputable def q := cos (π / 4)

private theorem q_sq : q ^ 2 = 1 / 2 := by
  rw [q, cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem q_lower : 2 / 3 ≤ q := by
  have h : 0 ≤ q := by rw [q, cos_pi_div_four]; positivity
  nlinarith [q_sq]

private theorem q_upper : q ≤ 0.71 := by nlinarith [q_sq]

private theorem cos_middle (u : ℝ) (hu : 0 ≤ u) (h : u ≤ 3 * π / 4) :
    -q ≤ cos u := by
  rw [q, ← cos_pi_sub]
  exact cos_le_cos_of_nonneg_of_le_pi hu (by linarith [pi_pos]) (by linarith)

private theorem cos_quarter (u : ℝ) (hu : 0 ≤ u) (h : u ≤ 3 * π / 8) :
    3 / 8 ≤ cos u := by
  have h2 := cos_middle (2 * u) (by linarith) (by linarith)
  rw [cos_two_mul] at h2
  have h0 := cos_nonneg_of_neg_pi_div_two_le_of_le
    (show -(π / 2) ≤ u by linarith [pi_pos]) (by linarith [pi_pos])
  nlinarith [q_upper]

theorem middle (x : ℕ) (hx : x ≤ 272) : w x ≤ 1.71 := by
  change 1 - cos (angle x) ≤ _
  have h := cos_middle (angle x) (angle_nonneg x) (by linarith [angle_upper hx, pi_pos])
  linarith [q_upper]

theorem quarter (x : ℕ) (hx : x ≤ 136) : w x ≤ 5 / 8 := by
  change 1 - cos (angle x) ≤ _
  have h := cos_quarter (angle x) (angle_nonneg x) (by linarith [angle_upper hx, pi_pos])
  linarith

/-- Replacing the integer half by the true half can only increase its weight. -/
private theorem charge_le (b : ℕ) (hb : b ≤ 546) :
    f b ≤ (if 273 < b ∧ b < 546 then 0 else sin (angle b) ^ 2) -
      cos (angle b / 2) + sin (angle b) := by
  have hh : angle (b / 2) ≤ angle b / 2 := by
    have h := angle_mono (show b / 2 + b / 2 ≤ b by omega)
    unfold angle at *
    rw [Nat.cast_add] at h
    linarith
  have hc := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg (b / 2))
    (by linarith [angle_upper hb, pi_pos] : angle b / 2 ≤ π) hh
  have hd : w (b + b) = 2 * sin (angle b) ^ 2 := by
    rw [w, show ((b + b : ℕ) : ℝ) * (π / 364) = 2 * angle b by
      unfold angle; push_cast; ring, cos_two_mul]
    linarith [sin_sq_add_cos_sq (angle b)]
  have he : w (546 + b) = 1 - sin (angle b) := by
    rw [w, show ((546 + b : ℕ) : ℝ) * (π / 364) = angle b + π / 2 + π by
      unfold angle; push_cast; ring, cos_add_pi, cos_add_pi_div_two, neg_neg]
  rw [f, hd, he, show w (b / 2) = 1 - cos (angle (b / 2)) from rfl]
  split_ifs <;> linarith

theorem endpoint : f 546 ≤ 0.71 := by
  have h := charge_le 546 le_rfl
  rw [ite_eq_right (by omega), show angle 546 = π / 2 + π by unfold angle; push_cast; ring,
    sin_add_pi, sin_pi_div_two, show (π / 2 + π) / 2 = π - π / 4 by ring,
    cos_pi_sub] at h
  have hq : cos (π / 4) ≤ 0.71 := q_upper
  linarith

/-- The half-angle cosine lies far enough above zero that
`(z + q)² ≥ 1` in the factorization of the double-angle cosine squared. -/
private theorem low_charge (u : ℝ) (hu : 0 ≤ u) (h : u ≤ 3 * π / 4) :
    sin u ^ 2 - cos (u / 2) + sin u ≤ 11 / 8 := by
  let z := cos (u / 2)
  have hz : 3 / 8 ≤ z := cos_quarter _ (by linarith) (by linarith)
  have hsum : 1 ≤ (z + q) ^ 2 := by nlinarith [q_lower]
  have hc : cos u = 2 * ((z - q) * (z + q)) := by
    have hd : cos u = 2 * z ^ 2 - 1 := by
      simpa only [show 2 * (u / 2) = u by ring] using cos_two_mul (u / 2)
    linarith [q_sq]
  have hsq : 4 * (z - q) ^ 2 ≤ cos u ^ 2 := by
    rw [hc, mul_pow, mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg (z - q)) (sub_nonneg.mpr hsum)]
  change sin u ^ 2 - z + sin u ≤ _
  linarith only [sin_sq_add_cos_sq u, sq_nonneg (1 - sin u), hsq,
    sq_nonneg (z - q + 1 / 12), q_lower]

private theorem small (b : ℕ) (hb : b ≤ 90) : f b ≤ 1 / 2 := by
  have h := charge_le b (by omega)
  rw [ite_eq_right (by omega)] at h
  have hu := angle_nonneg b
  have ha : angle b ≤ π / 4 := by linarith [angle_upper hb, pi_pos]
  have hc : q ≤ cos (angle b) :=
    cos_le_cos_of_nonneg_of_le_pi hu (by linarith [pi_pos]) ha
  have hs : sin (angle b) ≤ cos (angle b / 2) := by
    rw [← cos_pi_div_two_sub]
    apply cos_le_cos_of_nonneg_of_le_pi <;> linarith [pi_pos]
  have hsq := pow_le_pow_left₀ (show 0 ≤ q by linarith [q_lower]) hc 2
  linarith [sin_sq_add_cos_sq (angle b), q_sq]

private theorem large (b : ℕ) (hb : 364 ≤ b) (hb' : b < 546) : f b ≤ 0 := by
  have h := charge_le b hb'.le
  rw [ite_eq_left (by omega)] at h
  have hlow : π / 2 ≤ angle b / 2 := by linarith [angle_lower hb]
  have hhigh : angle b / 2 ≤ 3 * π / 4 := by linarith [angle_upper hb'.le]
  have hc := cos_nonpos_of_pi_div_two_le_of_le hlow (by linarith [pi_pos])
  have hs : q ≤ sin (angle b / 2) := by
    rw [← cos_pi_div_two_sub, ← cos_neg]
    apply cos_le_cos_of_nonneg_of_le_pi <;> linarith [pi_pos]
  have hd : sin (angle b) = 2 * sin (angle b / 2) * cos (angle b / 2) := by
    simpa only [show 2 * (angle b / 2) = angle b by ring] using sin_two_mul (angle b / 2)
  linarith only [h, hd, mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2 * sin (angle b / 2) - 1 by linarith [q_lower]) hc]

private theorem bound (b : ℕ) (hb : b < 546) : f b ≤ 11 / 8 := by
  by_cases hlarge : 364 ≤ b
  · linarith [large b hlarge hb]
  have h := charge_le b hb.le
  split_ifs at h with hmid
  · have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
      (show -(π / 2) ≤ angle b / 2 by linarith [angle_nonneg b, pi_pos])
      (by linarith [angle_upper (show b ≤ 364 by omega)])
    linarith [sin_le_one (angle b)]
  · exact h.trans (low_charge _ (angle_nonneg b)
      (by linarith [angle_upper (show b ≤ 273 by omega)]))

theorem base (b : ℕ) (hb : b < 546) : f b ≤ 19 / 8 := by linarith [bound b hb]

theorem matched (x y b : ℕ) (hx : x < y) (hy : y ≤ 272)
    (hb : b = y - x ∨ b = y + x) : f b + w x ≤ 19 / 8 := by
  have hb' : b < 546 := by omega
  by_cases h : x ≤ 182
  · have hw : w x ≤ 1 := by
      change 1 - cos (angle x) ≤ _
      have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
        (show -(π / 2) ≤ angle x by linarith [angle_nonneg x, pi_pos])
        (by linarith [angle_upper h])
      linarith
    linarith [bound b hb']
  · have hw := middle x (by omega)
    rcases hb with hd | hs
    · linarith [small b (by omega)]
    · linarith [large b (by omega) hb']

end ClassicalSchur.TerminalCharge546
