/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import SchurBounds.SchurFourCompact.FirstUse

/-!
# Base lemmas for the direct kernel proof of `S(4) ≤ 44`
-/

namespace ClassicalSchur.SchurFourCompact

private theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨v, hv⟩; interval_cases v <;> simp

theorem cases4 (x : Fin 4)
    (h0 : x = 0 → False) (h1 : x = 1 → False) (h2 : x = 2 → False) (h3 : x = 3 → False) : False := by
  rcases fin4_cases x with h | h | h | h
  · exact h0 h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem force0 {x : Fin 4} (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) : x = 0 := by
  rcases fin4_cases x with h | h | h | h <;> first | exact h | exact absurd h h1 | exact absurd h h2 | exact absurd h h3
theorem force1 {x : Fin 4} (h0 : x ≠ 0) (h2 : x ≠ 2) (h3 : x ≠ 3) : x = 1 := by
  rcases fin4_cases x with h | h | h | h <;> first | exact h | exact absurd h h0 | exact absurd h h2 | exact absurd h h3
theorem force2 {x : Fin 4} (h0 : x ≠ 0) (h1 : x ≠ 1) (h3 : x ≠ 3) : x = 2 := by
  rcases fin4_cases x with h | h | h | h <;> first | exact h | exact absurd h h0 | exact absurd h h1 | exact absurd h h3
theorem force3 {x : Fin 4} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) : x = 3 := by
  rcases fin4_cases x with h | h | h | h <;> first | exact h | exact absurd h h0 | exact absurd h h1 | exact absurd h h2

theorem ne_0_1 {x : Fin 4} (h : x = 0) : x ≠ 1 := fun h2 => by rw [h] at h2; cases h2
theorem ne_0_2 {x : Fin 4} (h : x = 0) : x ≠ 2 := fun h2 => by rw [h] at h2; cases h2
theorem ne_0_3 {x : Fin 4} (h : x = 0) : x ≠ 3 := fun h2 => by rw [h] at h2; cases h2
theorem ne_1_0 {x : Fin 4} (h : x = 1) : x ≠ 0 := fun h2 => by rw [h] at h2; cases h2
theorem ne_1_2 {x : Fin 4} (h : x = 1) : x ≠ 2 := fun h2 => by rw [h] at h2; cases h2
theorem ne_1_3 {x : Fin 4} (h : x = 1) : x ≠ 3 := fun h2 => by rw [h] at h2; cases h2
theorem ne_2_0 {x : Fin 4} (h : x = 2) : x ≠ 0 := fun h2 => by rw [h] at h2; cases h2
theorem ne_2_1 {x : Fin 4} (h : x = 2) : x ≠ 1 := fun h2 => by rw [h] at h2; cases h2
theorem ne_2_3 {x : Fin 4} (h : x = 2) : x ≠ 3 := fun h2 => by rw [h] at h2; cases h2
theorem ne_3_0 {x : Fin 4} (h : x = 3) : x ≠ 0 := fun h2 => by rw [h] at h2; cases h2
theorem ne_3_1 {x : Fin 4} (h : x = 3) : x ≠ 1 := fun h2 => by rw [h] at h2; cases h2
theorem ne_3_2 {x : Fin 4} (h : x = 3) : x ≠ 2 := fun h2 => by rw [h] at h2; cases h2

private theorem bad_double {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a + a = b) (hb : b ≤ 45) {k : Fin 4} (h1 : c a = k) (h2 : c b = k) : False :=
  hc a a ha ha (hab ▸ hb) rfl (by rw [hab, h2, h1])

private theorem bad_triple {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {a b s : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsum : a + b = s) (hs : s ≤ 45) {k : Fin 4}
    (h1 : c a = k) (h2 : c b = k) (h3 : c s = k) : False :=
  hc a b ha hb (hsum ▸ hs) (h1.trans h2.symm) (by rw [hsum, h3, h1])

theorem d_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) : c 2 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_1_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 2 = k) : c 1 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) : c 4 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_2_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 4 = k) : c 2 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_3 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) : c 6 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_3_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 6 = k) : c 3 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_4 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) : c 8 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_4_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 8 = k) : c 4 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_5 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) : c 10 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_5_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) : c 5 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_6 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) : c 12 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_6_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) : c 6 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_7 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) : c 14 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_7_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) : c 7 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_8 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) : c 16 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_8_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) : c 8 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_9 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) : c 18 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_9_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) : c 9 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) : c 20 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_10_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) : c 10 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) : c 22 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_11_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) : c 11 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) : c 24 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_12_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) : c 12 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) : c 26 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_13_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) : c 13 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) : c 28 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_14_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) : c 14 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) : c 30 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_15_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) : c 15 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) : c 32 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_16_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) : c 16 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) : c 34 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_17_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) : c 17 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) : c 36 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_18_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) : c 18 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) : c 38 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_19_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 38 = k) : c 19 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) : c 40 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_20_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 40 = k) : c 20 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 21 = k) : c 42 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_21_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 42 = k) : c 21 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 22 = k) : c 44 ≠ k :=
  fun h2 => bad_double hc (by decide) (by decide) (by decide) h1 h2
theorem d_22_lo {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 44 = k) : c 22 ≠ k :=
  fun h1 => bad_double hc (by decide) (by decide) (by decide) h1 h2

theorem t_1_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 2 = k) : c 3 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_2_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 2 = k) (h3 : c 3 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_2_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 3 = k) : c 2 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_3 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 3 = k) : c 4 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_3_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 3 = k) (h3 : c 4 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_3_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 4 = k) : c 3 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_4 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 4 = k) : c 5 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_4_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 4 = k) (h3 : c 5 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_4_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 5 = k) : c 4 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_5 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 5 = k) : c 6 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_5_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 5 = k) (h3 : c 6 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_5_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 6 = k) : c 5 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_6 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 6 = k) : c 7 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_6_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 6 = k) (h3 : c 7 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_6_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 7 = k) : c 6 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_7 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 7 = k) : c 8 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_7_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 7 = k) (h3 : c 8 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_7_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 8 = k) : c 7 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_8 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 8 = k) : c 9 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_8_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 8 = k) (h3 : c 9 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_8_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 9 = k) : c 8 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_9 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 9 = k) : c 10 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_9_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 9 = k) (h3 : c 10 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_9_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 10 = k) : c 9 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 10 = k) : c 11 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_10_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) (h3 : c 11 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_10_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 11 = k) : c 10 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 11 = k) : c 12 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 12 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 12 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 12 = k) : c 13 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 13 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 13 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 13 = k) : c 14 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 14 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 14 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 14 = k) : c 15 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 15 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 15 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 15 = k) : c 16 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 16 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 16 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 16 = k) : c 17 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 17 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 17 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 17 = k) : c 18 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 18 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 18 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 18 = k) : c 19 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 19 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 19 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 19 = k) : c 20 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 20 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 20 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 20 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 21 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 21 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 21 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 22 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 22 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 22 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 23 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 23 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 23 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 24 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 24 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 24 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 25 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 25 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 25 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 26 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 26 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 26 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 27 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 27 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 27 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 28 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 28 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 28 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 29 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 29 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 29 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 30 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 30 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 30 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 31 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 31 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 31 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 32 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 32 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 32 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 33 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 33 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 33 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 34 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 34 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 34 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 35 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 35 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 35 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 36 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 36 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_36 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 36 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_36_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) (h3 : c 37 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_36_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 37 = k) : c 36 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_37 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 37 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_37_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 37 = k) (h3 : c 38 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_37_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 38 = k) : c 37 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_38 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 38 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_38_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 38 = k) (h3 : c 39 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_38_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 39 = k) : c 38 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_39 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 39 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_39_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 39 = k) (h3 : c 40 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_39_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 40 = k) : c 39 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_40 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 40 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_40_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 40 = k) (h3 : c 41 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_40_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 41 = k) : c 40 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_41 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 41 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_41_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 41 = k) (h3 : c 42 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_41_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 42 = k) : c 41 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_42 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 42 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_42_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 42 = k) (h3 : c 43 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_42_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 43 = k) : c 42 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_43 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 43 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_43_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 43 = k) (h3 : c 44 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_43_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 44 = k) : c 43 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_44 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h2 : c 44 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_44_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 44 = k) (h3 : c 45 = k) : c 1 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_1_44_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 1 = k) (h3 : c 45 = k) : c 44 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_3 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 3 = k) : c 5 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_3_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 3 = k) (h3 : c 5 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_3_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 5 = k) : c 3 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_4 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 4 = k) : c 6 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_4_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 4 = k) (h3 : c 6 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_4_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 6 = k) : c 4 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_5 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 5 = k) : c 7 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_5_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 5 = k) (h3 : c 7 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_5_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 7 = k) : c 5 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_6 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 6 = k) : c 8 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_6_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 6 = k) (h3 : c 8 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_6_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 8 = k) : c 6 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_7 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 7 = k) : c 9 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_7_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 7 = k) (h3 : c 9 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_7_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 9 = k) : c 7 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_8 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 8 = k) : c 10 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_8_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 8 = k) (h3 : c 10 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_8_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 10 = k) : c 8 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_9 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 9 = k) : c 11 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_9_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 9 = k) (h3 : c 11 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_9_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 11 = k) : c 9 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 10 = k) : c 12 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_10_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) (h3 : c 12 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_10_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 12 = k) : c 10 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 11 = k) : c 13 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 13 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 13 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 12 = k) : c 14 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 14 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 14 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 13 = k) : c 15 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 15 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 15 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 14 = k) : c 16 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 16 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 16 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 15 = k) : c 17 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 17 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 17 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 16 = k) : c 18 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 18 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 18 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 17 = k) : c 19 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 19 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 19 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 18 = k) : c 20 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 20 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 20 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 19 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 21 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 21 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 20 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 22 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 22 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 21 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 23 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 23 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 22 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 24 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 24 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 23 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 25 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 25 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 24 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 26 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 26 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 25 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 27 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 27 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 26 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 28 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 28 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 27 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 29 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 29 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 28 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 30 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 30 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 29 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 31 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 31 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 30 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 32 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 32 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 31 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 33 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 33 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 32 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 34 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 34 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 33 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 35 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 35 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 34 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 36 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 36 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 35 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 37 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 37 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_36 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 36 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_36_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) (h3 : c 38 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_36_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 38 = k) : c 36 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_37 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 37 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_37_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 37 = k) (h3 : c 39 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_37_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 39 = k) : c 37 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_38 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 38 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_38_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 38 = k) (h3 : c 40 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_38_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 40 = k) : c 38 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_39 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 39 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_39_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 39 = k) (h3 : c 41 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_39_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 41 = k) : c 39 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_40 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 40 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_40_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 40 = k) (h3 : c 42 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_40_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 42 = k) : c 40 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_41 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 41 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_41_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 41 = k) (h3 : c 43 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_41_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 43 = k) : c 41 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_42 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 42 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_42_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 42 = k) (h3 : c 44 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_42_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 44 = k) : c 42 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_43 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h2 : c 43 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_43_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 43 = k) (h3 : c 45 = k) : c 2 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_2_43_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 2 = k) (h3 : c 45 = k) : c 43 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_4 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 4 = k) : c 7 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_4_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 4 = k) (h3 : c 7 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_4_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 7 = k) : c 4 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_5 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 5 = k) : c 8 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_5_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 5 = k) (h3 : c 8 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_5_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 8 = k) : c 5 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_6 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 6 = k) : c 9 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_6_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 6 = k) (h3 : c 9 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_6_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 9 = k) : c 6 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_7 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 7 = k) : c 10 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_7_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 7 = k) (h3 : c 10 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_7_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 10 = k) : c 7 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_8 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 8 = k) : c 11 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_8_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 8 = k) (h3 : c 11 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_8_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 11 = k) : c 8 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_9 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 9 = k) : c 12 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_9_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 9 = k) (h3 : c 12 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_9_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 12 = k) : c 9 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 10 = k) : c 13 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_10_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) (h3 : c 13 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_10_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 13 = k) : c 10 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 11 = k) : c 14 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 14 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 14 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 12 = k) : c 15 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 15 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 15 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 13 = k) : c 16 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 16 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 16 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 14 = k) : c 17 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 17 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 17 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 15 = k) : c 18 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 18 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 18 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 16 = k) : c 19 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 19 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 19 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 17 = k) : c 20 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 20 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 20 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 18 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 21 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 21 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 19 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 22 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 22 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 20 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 23 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 23 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 21 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 24 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 24 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 22 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 25 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 25 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 23 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 26 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 26 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 24 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 27 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 27 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 25 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 28 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 28 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 26 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 29 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 29 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 27 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 30 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 30 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 28 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 31 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 31 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 29 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 32 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 32 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 30 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 33 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 33 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 31 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 34 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 34 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 32 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 35 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 35 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 33 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 36 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 36 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 34 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 37 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 37 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 35 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 38 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 38 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_36 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 36 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_36_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) (h3 : c 39 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_36_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 39 = k) : c 36 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_37 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 37 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_37_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 37 = k) (h3 : c 40 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_37_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 40 = k) : c 37 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_38 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 38 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_38_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 38 = k) (h3 : c 41 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_38_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 41 = k) : c 38 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_39 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 39 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_39_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 39 = k) (h3 : c 42 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_39_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 42 = k) : c 39 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_40 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 40 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_40_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 40 = k) (h3 : c 43 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_40_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 43 = k) : c 40 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_41 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 41 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_41_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 41 = k) (h3 : c 44 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_41_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 44 = k) : c 41 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_42 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h2 : c 42 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_42_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 42 = k) (h3 : c 45 = k) : c 3 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_3_42_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 3 = k) (h3 : c 45 = k) : c 42 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_5 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 5 = k) : c 9 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_5_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 5 = k) (h3 : c 9 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_5_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 9 = k) : c 5 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_6 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 6 = k) : c 10 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_6_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 6 = k) (h3 : c 10 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_6_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 10 = k) : c 6 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_7 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 7 = k) : c 11 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_7_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 7 = k) (h3 : c 11 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_7_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 11 = k) : c 7 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_8 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 8 = k) : c 12 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_8_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 8 = k) (h3 : c 12 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_8_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 12 = k) : c 8 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_9 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 9 = k) : c 13 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_9_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 9 = k) (h3 : c 13 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_9_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 13 = k) : c 9 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 10 = k) : c 14 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_10_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) (h3 : c 14 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_10_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 14 = k) : c 10 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 11 = k) : c 15 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 15 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 15 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 12 = k) : c 16 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 16 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 16 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 13 = k) : c 17 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 17 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 17 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 14 = k) : c 18 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 18 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 18 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 15 = k) : c 19 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 19 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 19 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 16 = k) : c 20 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 20 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 20 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 17 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 21 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 21 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 18 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 22 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 22 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 19 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 23 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 23 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 20 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 24 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 24 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 21 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 25 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 25 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 22 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 26 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 26 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 23 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 27 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 27 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 24 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 28 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 28 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 25 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 29 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 29 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 26 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 30 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 30 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 27 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 31 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 31 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 28 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 32 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 32 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 29 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 33 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 33 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 30 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 34 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 34 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 31 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 35 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 35 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 32 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 36 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 36 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 33 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 37 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 37 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 34 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 38 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 38 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 35 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 39 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 39 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_36 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 36 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_36_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) (h3 : c 40 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_36_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 40 = k) : c 36 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_37 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 37 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_37_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 37 = k) (h3 : c 41 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_37_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 41 = k) : c 37 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_38 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 38 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_38_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 38 = k) (h3 : c 42 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_38_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 42 = k) : c 38 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_39 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 39 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_39_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 39 = k) (h3 : c 43 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_39_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 43 = k) : c 39 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_40 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 40 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_40_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 40 = k) (h3 : c 44 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_40_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 44 = k) : c 40 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_41 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h2 : c 41 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_41_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 41 = k) (h3 : c 45 = k) : c 4 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_4_41_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 4 = k) (h3 : c 45 = k) : c 41 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_6 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 6 = k) : c 11 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_6_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 6 = k) (h3 : c 11 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_6_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 11 = k) : c 6 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_7 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 7 = k) : c 12 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_7_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 7 = k) (h3 : c 12 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_7_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 12 = k) : c 7 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_8 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 8 = k) : c 13 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_8_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 8 = k) (h3 : c 13 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_8_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 13 = k) : c 8 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_9 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 9 = k) : c 14 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_9_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 9 = k) (h3 : c 14 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_9_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 14 = k) : c 9 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 10 = k) : c 15 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_10_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) (h3 : c 15 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_10_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 15 = k) : c 10 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 11 = k) : c 16 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 16 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 16 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 12 = k) : c 17 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 17 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 17 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 13 = k) : c 18 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 18 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 18 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 14 = k) : c 19 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 19 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 19 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 15 = k) : c 20 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 20 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 20 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 16 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 21 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 21 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 17 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 22 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 22 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 18 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 23 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 23 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 19 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 24 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 24 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 20 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 25 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 25 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 21 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 26 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 26 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 22 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 27 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 27 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 23 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 28 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 28 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 24 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 29 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 29 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 25 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 30 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 30 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 26 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 31 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 31 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 27 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 32 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 32 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 28 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 33 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 33 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 29 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 34 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 34 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 30 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 35 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 35 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 31 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 36 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 36 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 32 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 37 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 37 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 33 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 38 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 38 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 34 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 39 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 39 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 35 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 40 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 40 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_36 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 36 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_36_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) (h3 : c 41 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_36_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 41 = k) : c 36 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_37 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 37 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_37_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 37 = k) (h3 : c 42 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_37_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 42 = k) : c 37 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_38 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 38 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_38_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 38 = k) (h3 : c 43 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_38_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 43 = k) : c 38 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_39 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 39 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_39_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 39 = k) (h3 : c 44 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_39_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 44 = k) : c 39 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_40 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h2 : c 40 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_40_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 40 = k) (h3 : c 45 = k) : c 5 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_5_40_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 5 = k) (h3 : c 45 = k) : c 40 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_7 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 7 = k) : c 13 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_7_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 7 = k) (h3 : c 13 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_7_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 13 = k) : c 7 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_8 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 8 = k) : c 14 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_8_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 8 = k) (h3 : c 14 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_8_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 14 = k) : c 8 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_9 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 9 = k) : c 15 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_9_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 9 = k) (h3 : c 15 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_9_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 15 = k) : c 9 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 10 = k) : c 16 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_10_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) (h3 : c 16 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_10_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 16 = k) : c 10 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 11 = k) : c 17 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 17 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 17 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 12 = k) : c 18 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 18 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 18 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 13 = k) : c 19 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 19 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 19 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 14 = k) : c 20 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 20 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 20 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 15 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 21 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 21 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 16 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 22 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 22 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 17 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 23 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 23 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 18 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 24 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 24 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 19 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 25 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 25 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 20 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 26 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 26 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 21 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 27 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 27 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 22 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 28 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 28 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 23 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 29 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 29 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 24 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 30 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 30 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 25 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 31 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 31 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 26 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 32 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 32 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 27 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 33 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 33 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 28 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 34 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 34 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 29 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 35 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 35 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 30 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 36 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 36 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 31 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 37 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 37 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 32 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 38 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 38 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 33 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 39 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 39 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 34 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 40 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 40 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 35 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 41 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 41 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_36 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 36 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_36_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) (h3 : c 42 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_36_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 42 = k) : c 36 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_37 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 37 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_37_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 37 = k) (h3 : c 43 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_37_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 43 = k) : c 37 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_38 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 38 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_38_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 38 = k) (h3 : c 44 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_38_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 44 = k) : c 38 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_39 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h2 : c 39 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_39_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 39 = k) (h3 : c 45 = k) : c 6 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_6_39_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 6 = k) (h3 : c 45 = k) : c 39 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_8 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 8 = k) : c 15 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_8_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 8 = k) (h3 : c 15 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_8_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 15 = k) : c 8 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_9 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 9 = k) : c 16 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_9_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 9 = k) (h3 : c 16 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_9_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 16 = k) : c 9 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 10 = k) : c 17 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_10_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) (h3 : c 17 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_10_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 17 = k) : c 10 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 11 = k) : c 18 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 18 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 18 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 12 = k) : c 19 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 19 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 19 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 13 = k) : c 20 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 20 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 20 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 14 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 21 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 21 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 15 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 22 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 22 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 16 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 23 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 23 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 17 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 24 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 24 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 18 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 25 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 25 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 19 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 26 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 26 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 20 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 27 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 27 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 21 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 28 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 28 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 22 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 29 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 29 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 23 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 30 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 30 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 24 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 31 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 31 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 25 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 32 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 32 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 26 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 33 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 33 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 27 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 34 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 34 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 28 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 35 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 35 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 29 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 36 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 36 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 30 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 37 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 37 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 31 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 38 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 38 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 32 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 39 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 39 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 33 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 40 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 40 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 34 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 41 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 41 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 35 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 42 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 42 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_36 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 36 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_36_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) (h3 : c 43 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_36_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 43 = k) : c 36 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_37 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 37 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_37_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 37 = k) (h3 : c 44 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_37_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 44 = k) : c 37 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_38 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h2 : c 38 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_38_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 38 = k) (h3 : c 45 = k) : c 7 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_7_38_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 7 = k) (h3 : c 45 = k) : c 38 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_9 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 9 = k) : c 17 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_9_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 9 = k) (h3 : c 17 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_9_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 17 = k) : c 9 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 10 = k) : c 18 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_10_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) (h3 : c 18 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_10_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 18 = k) : c 10 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 11 = k) : c 19 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 19 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 19 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 12 = k) : c 20 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 20 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 20 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 13 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 21 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 21 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 14 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 22 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 22 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 15 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 23 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 23 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 16 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 24 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 24 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 17 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 25 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 25 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 18 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 26 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 26 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 19 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 27 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 27 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 20 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 28 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 28 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 21 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 29 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 29 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 22 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 30 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 30 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 23 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 31 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 31 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 24 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 32 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 32 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 25 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 33 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 33 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 26 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 34 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 34 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 27 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 35 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 35 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 28 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 36 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 36 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 29 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 37 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 37 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 30 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 38 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 38 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 31 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 39 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 39 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 32 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 40 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 40 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 33 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 41 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 41 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 34 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 42 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 42 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 35 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 43 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 43 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_36 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 36 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_36_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) (h3 : c 44 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_36_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 44 = k) : c 36 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_37 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h2 : c 37 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_37_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 37 = k) (h3 : c 45 = k) : c 8 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_8_37_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 8 = k) (h3 : c 45 = k) : c 37 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_10 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 10 = k) : c 19 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_10_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 10 = k) (h3 : c 19 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_10_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 19 = k) : c 10 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 11 = k) : c 20 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 20 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 20 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 12 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 21 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 21 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 13 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 22 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 22 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 14 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 23 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 23 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 15 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 24 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 24 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 16 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 25 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 25 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 17 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 26 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 26 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 18 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 27 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 27 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 19 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 28 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 28 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 20 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 29 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 29 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 21 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 30 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 30 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 22 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 31 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 31 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 23 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 32 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 32 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 24 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 33 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 33 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 25 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 34 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 34 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 26 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 35 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 35 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 27 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 36 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 36 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 28 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 37 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 37 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 29 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 38 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 38 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 30 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 39 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 39 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 31 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 40 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 40 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 32 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 41 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 41 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 33 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 42 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 42 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 34 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 43 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 43 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 35 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 44 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 44 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_36 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h2 : c 36 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_36_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 36 = k) (h3 : c 45 = k) : c 9 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_9_36_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 9 = k) (h3 : c 45 = k) : c 36 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_11 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 11 = k) : c 21 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_11_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 11 = k) (h3 : c 21 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_11_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 21 = k) : c 11 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 12 = k) : c 22 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 22 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 22 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 13 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 23 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 23 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 14 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 24 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 24 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 15 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 25 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 25 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 16 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 26 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 26 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 17 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 27 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 27 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 18 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 28 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 28 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 19 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 29 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 29 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 20 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 30 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 30 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 21 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 31 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 31 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 22 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 32 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 32 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 23 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 33 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 33 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 24 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 34 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 34 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 25 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 35 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 35 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 26 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 36 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 36 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 27 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 37 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 37 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 28 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 38 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 38 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 29 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 39 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 39 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 30 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 40 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 40 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 31 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 41 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 41 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 32 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 42 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 42 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 33 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 43 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 43 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 34 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 44 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 44 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_35 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h2 : c 35 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_35_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 35 = k) (h3 : c 45 = k) : c 10 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_10_35_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 10 = k) (h3 : c 45 = k) : c 35 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_12 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 12 = k) : c 23 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_12_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 12 = k) (h3 : c 23 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_12_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 23 = k) : c 12 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 13 = k) : c 24 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 24 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 24 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 14 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 25 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 25 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 15 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 26 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 26 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 16 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 27 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 27 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 17 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 28 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 28 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 18 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 29 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 29 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 19 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 30 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 30 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 20 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 31 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 31 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 21 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 32 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 32 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 22 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 33 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 33 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 23 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 34 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 34 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 24 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 35 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 35 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 25 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 36 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 36 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 26 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 37 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 37 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 27 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 38 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 38 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 28 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 39 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 39 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 29 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 40 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 40 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 30 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 41 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 41 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 31 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 42 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 42 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 32 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 43 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 43 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 33 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 44 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 44 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_34 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h2 : c 34 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_34_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 34 = k) (h3 : c 45 = k) : c 11 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_11_34_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 11 = k) (h3 : c 45 = k) : c 34 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_13 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 13 = k) : c 25 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_13_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 13 = k) (h3 : c 25 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_13_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 25 = k) : c 13 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 14 = k) : c 26 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 26 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 26 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 15 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 27 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 27 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 16 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 28 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 28 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 17 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 29 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 29 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 18 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 30 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 30 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 19 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 31 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 31 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 20 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 32 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 32 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 21 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 33 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 33 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 22 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 34 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 34 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 23 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 35 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 35 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 24 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 36 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 36 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 25 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 37 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 37 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 26 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 38 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 38 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 27 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 39 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 39 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 28 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 40 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 40 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 29 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 41 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 41 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 30 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 42 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 42 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 31 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 43 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 43 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 32 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 44 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 44 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_33 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h2 : c 33 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_33_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 33 = k) (h3 : c 45 = k) : c 12 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_12_33_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 12 = k) (h3 : c 45 = k) : c 33 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_14 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 14 = k) : c 27 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_14_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 14 = k) (h3 : c 27 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_14_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 27 = k) : c 14 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 15 = k) : c 28 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 28 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 28 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 16 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 29 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 29 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 17 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 30 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 30 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 18 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 31 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 31 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 19 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 32 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 32 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 20 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 33 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 33 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 21 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 34 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 34 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 22 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 35 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 35 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 23 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 36 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 36 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 24 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 37 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 37 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 25 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 38 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 38 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 26 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 39 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 39 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 27 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 40 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 40 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 28 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 41 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 41 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 29 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 42 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 42 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 30 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 43 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 43 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 31 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 44 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 44 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_32 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h2 : c 32 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_32_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 32 = k) (h3 : c 45 = k) : c 13 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_13_32_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 13 = k) (h3 : c 45 = k) : c 32 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_15 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 15 = k) : c 29 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_15_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 15 = k) (h3 : c 29 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_15_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 29 = k) : c 15 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 16 = k) : c 30 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 30 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 30 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 17 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 31 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 31 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 18 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 32 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 32 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 19 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 33 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 33 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 20 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 34 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 34 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 21 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 35 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 35 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 22 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 36 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 36 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 23 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 37 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 37 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 24 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 38 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 38 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 25 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 39 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 39 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 26 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 40 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 40 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 27 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 41 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 41 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 28 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 42 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 42 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 29 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 43 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 43 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 30 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 44 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 44 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_31 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h2 : c 31 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_31_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 31 = k) (h3 : c 45 = k) : c 14 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_14_31_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 14 = k) (h3 : c 45 = k) : c 31 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_16 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 16 = k) : c 31 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_16_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 16 = k) (h3 : c 31 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_16_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 31 = k) : c 16 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 17 = k) : c 32 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 32 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 32 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 18 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 33 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 33 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 19 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 34 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 34 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 20 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 35 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 35 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 21 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 36 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 36 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 22 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 37 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 37 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 23 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 38 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 38 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 24 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 39 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 39 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 25 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 40 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 40 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 26 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 41 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 41 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 27 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 42 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 42 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 28 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 43 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 43 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 29 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 44 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 44 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_30 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h2 : c 30 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_30_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 30 = k) (h3 : c 45 = k) : c 15 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_15_30_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 15 = k) (h3 : c 45 = k) : c 30 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_17 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 17 = k) : c 33 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_17_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 17 = k) (h3 : c 33 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_17_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 33 = k) : c 17 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 18 = k) : c 34 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 34 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 34 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 19 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 35 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 35 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 20 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 36 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 36 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 21 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 37 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 37 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 22 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 38 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 38 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 23 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 39 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 39 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 24 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 40 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 40 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 25 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 41 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 41 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 26 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 42 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 42 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 27 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 43 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 43 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 28 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 44 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 44 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_29 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h2 : c 29 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_29_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 29 = k) (h3 : c 45 = k) : c 16 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_16_29_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 16 = k) (h3 : c 45 = k) : c 29 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_18 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 18 = k) : c 35 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_18_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 18 = k) (h3 : c 35 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_18_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 35 = k) : c 18 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 19 = k) : c 36 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 36 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 36 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 20 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 37 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 37 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 21 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 38 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 38 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 22 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 39 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 39 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 23 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 40 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 40 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 24 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 41 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 41 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 25 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 42 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 42 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 26 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 43 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 43 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 27 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 44 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 44 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_28 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h2 : c 28 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_28_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 28 = k) (h3 : c 45 = k) : c 17 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_17_28_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 17 = k) (h3 : c 45 = k) : c 28 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_19 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h2 : c 19 = k) : c 37 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_19_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 19 = k) (h3 : c 37 = k) : c 18 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_19_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h3 : c 37 = k) : c 19 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h2 : c 20 = k) : c 38 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 38 = k) : c 18 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h3 : c 38 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h2 : c 21 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 39 = k) : c 18 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h3 : c 39 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h2 : c 22 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 40 = k) : c 18 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h3 : c 40 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h2 : c 23 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 41 = k) : c 18 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h3 : c 41 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h2 : c 24 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 42 = k) : c 18 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h3 : c 42 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h2 : c 25 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 43 = k) : c 18 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h3 : c 43 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h2 : c 26 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 44 = k) : c 18 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h3 : c 44 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_27 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h2 : c 27 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_27_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 27 = k) (h3 : c 45 = k) : c 18 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_18_27_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 18 = k) (h3 : c 45 = k) : c 27 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_20 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h2 : c 20 = k) : c 39 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_20_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 20 = k) (h3 : c 39 = k) : c 19 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_20_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h3 : c 39 = k) : c 20 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h2 : c 21 = k) : c 40 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 40 = k) : c 19 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h3 : c 40 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h2 : c 22 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 41 = k) : c 19 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h3 : c 41 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h2 : c 23 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 42 = k) : c 19 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h3 : c 42 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h2 : c 24 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 43 = k) : c 19 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h3 : c 43 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h2 : c 25 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 44 = k) : c 19 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h3 : c 44 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_26 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h2 : c 26 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_26_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 26 = k) (h3 : c 45 = k) : c 19 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_19_26_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 19 = k) (h3 : c 45 = k) : c 26 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_21 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h2 : c 21 = k) : c 41 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_21_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 21 = k) (h3 : c 41 = k) : c 20 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_21_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h3 : c 41 = k) : c 21 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h2 : c 22 = k) : c 42 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 42 = k) : c 20 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h3 : c 42 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h2 : c 23 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 43 = k) : c 20 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h3 : c 43 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h2 : c 24 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 44 = k) : c 20 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h3 : c 44 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_25 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h2 : c 25 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_25_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 25 = k) (h3 : c 45 = k) : c 20 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_20_25_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 20 = k) (h3 : c 45 = k) : c 25 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_21_22 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 21 = k) (h2 : c 22 = k) : c 43 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_21_22_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 22 = k) (h3 : c 43 = k) : c 21 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_21_22_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 21 = k) (h3 : c 43 = k) : c 22 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_21_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 21 = k) (h2 : c 23 = k) : c 44 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_21_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 44 = k) : c 21 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_21_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 21 = k) (h3 : c 44 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_21_24 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 21 = k) (h2 : c 24 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_21_24_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 24 = k) (h3 : c 45 = k) : c 21 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_21_24_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 21 = k) (h3 : c 45 = k) : c 24 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_22_23 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 22 = k) (h2 : c 23 = k) : c 45 ≠ k :=
  fun h3 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_22_23_1 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h2 : c 23 = k) (h3 : c 45 = k) : c 22 ≠ k :=
  fun h1 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3
theorem t_22_23_2 {c : ℕ → Fin 4} (hc : SchurColoring 45 c) {k : Fin 4} (h1 : c 22 = k) (h3 : c 45 = k) : c 23 ≠ k :=
  fun h2 => bad_triple hc (by decide) (by decide) (by decide) (by decide) h1 h2 h3

def NoTwoBelow (c : ℕ → Fin 4) (n : ℕ) : Prop := ∀ j, 1 ≤ j → j < n → c j ≠ 2

theorem ntb_base {c : ℕ → Fin 4} (h1 : c 1 = 0) (h2 : c 2 = 1) : NoTwoBelow c 3 := by
  intro j hj1 hj3 hc2; interval_cases j
  · rw [h1] at hc2; cases hc2
  · rw [h2] at hc2; cases hc2

theorem ntb_step {c : ℕ → Fin 4} {n : ℕ} (h : NoTwoBelow c n) (hn : c n ≠ 2) : NoTwoBelow c (n + 1) := by
  intro j hj1 hjlt; by_cases heq : j = n
  · subst heq; exact hn
  · exact h j hj1 (by omega)

private theorem fu_ban {c : ℕ → Fin 4} (hf : FirstUse c 45) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 45)
    (h : NoTwoBelow c t) : c t ≠ 3 := by
  intro hc3
  obtain ⟨j, hj1, hjle, hcj⟩ := hf.exists_eq_of_le (x := t) (j := 2) ht1 ht2 (by rw [hc3]; decide)
  have hjlt : j < t := by
    rcases lt_or_eq_of_le hjle with hlt | rfl
    · exact hlt
    · have : (c j).val = 3 := by rw [hc3]; rfl
      omega
  exact h j hj1 hjlt (Fin.ext hcj)

theorem fu_3 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 3) : c 3 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_4 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 4) : c 4 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_5 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 5) : c 5 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_6 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 6) : c 6 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_7 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 7) : c 7 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_8 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 8) : c 8 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_9 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 9) : c 9 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_10 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 10) : c 10 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_11 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 11) : c 11 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_12 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 12) : c 12 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_13 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 13) : c 13 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_14 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 14) : c 14 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_15 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 15) : c 15 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_16 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 16) : c 16 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_17 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 17) : c 17 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_18 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 18) : c 18 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_19 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 19) : c 19 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_20 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 20) : c 20 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_21 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 21) : c 21 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_22 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 22) : c 22 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_23 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 23) : c 23 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_24 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 24) : c 24 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_25 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 25) : c 25 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_26 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 26) : c 26 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_27 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 27) : c 27 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_28 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 28) : c 28 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_29 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 29) : c 29 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_30 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 30) : c 30 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_31 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 31) : c 31 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_32 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 32) : c 32 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_33 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 33) : c 33 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_34 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 34) : c 34 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_35 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 35) : c 35 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_36 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 36) : c 36 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_37 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 37) : c 37 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_38 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 38) : c 38 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_39 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 39) : c 39 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_40 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 40) : c 40 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_41 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 41) : c 41 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_42 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 42) : c 42 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_43 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 43) : c 43 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_44 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 44) : c 44 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h
theorem fu_45 {c : ℕ → Fin 4} (hf : FirstUse c 45) (h : NoTwoBelow c 45) : c 45 ≠ 3 :=
  fu_ban hf (by decide) (by decide) h

end ClassicalSchur.SchurFourCompact
