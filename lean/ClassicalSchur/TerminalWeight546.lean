/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib

/-!
# Weighted coverage of a maximal class containing 546

Count an unordered sum or difference twice. A diagonal sum gets an extra
copy because it has only one ordering. Sums involving the endpoint are
outside the interval, so their weights can pay for the doubling witnesses.
-/

namespace ClassicalSchur.TerminalWeight546

open Finset

private def cost (A : Finset ℕ) : (ℕ → ℝ) →+ ℝ where
  toFun u := 2 * (∑ x ∈ A, u x) + (∑ x ∈ A, u (x+x)) +
    ∑ x ∈ A, ∑ y ∈ A, (u (x+y) + u (Nat.dist x y))
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, sum_add_distrib]
    ring

private def withHalves (A : Finset ℕ) : (ℕ → ℝ) →+ ℝ where
  toFun u := cost A u + 2 * (∑ x ∈ A, u (x / 2))
  map_zero' := by simp
  map_add' u v := by
    simp only [map_add, Pi.add_apply, sum_add_distrib]
    ring

private theorem twoRows (A : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ x y, 0 ≤ F x y) (hs : ∀ x y, F x y = F y x)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    2 * F a b ≤ ∑ x ∈ A, ∑ y ∈ A, F x y := by
  have hsub : ({a, b} : Finset ℕ) ⊆ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  calc
    _ = F a b + F b a := by rw [hs b a, two_mul]
    _ ≤ ∑ x ∈ ({a, b} : Finset ℕ), ∑ y ∈ A, F x y := by
      rw [sum_pair hne]
      exact add_le_add (single_le_sum (fun y _ => hF a y) hb)
        (single_le_sum (fun y _ => hF b y) ha)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => sum_nonneg fun y _ => hF x y)

private theorem point (A : Finset ℕ) (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (z : ℕ) (hz : 1 ≤ z)
    (hc : z ∈ A ∨ (∃ a ∈ A, ∃ b ∈ A, a + b = z) ∨
      (∃ a ∈ A, ∃ b ∈ A, a + z = b) ∨ 2*z ∈ A) :
    2 * u z ≤ withHalves A u := by
  let F := fun x y : ℕ => u (x+y) + u (Nat.dist x y)
  have hF : ∀ x y, 0 ≤ F x y := fun x y => add_nonneg (hu _) (hu _)
  have hs : ∀ x y, F x y = F y x := by
    intro x y
    simp only [F, Nat.add_comm x y, Nat.dist_comm x y]
  have h₁ : 0 ≤ ∑ x ∈ A, u x := sum_nonneg fun x _ => hu _
  have h₂ : 0 ≤ ∑ x ∈ A, u (x+x) := sum_nonneg fun x _ => hu _
  have h₃ : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, F x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => hF x y
  have h₄ : 0 ≤ ∑ x ∈ A, u (x / 2) := sum_nonneg fun x _ => hu _
  change 2 * u z ≤ 2 * (∑ x ∈ A, u x) + (∑ x ∈ A, u (x+x)) +
    (∑ x ∈ A, ∑ y ∈ A, F x y) + 2 * (∑ x ∈ A, u (x / 2))
  rcases hc with hzA | ⟨a,ha,b,hb,rfl⟩ | ⟨a,ha,b,hb,hab⟩ | hd
  · linarith [single_le_sum (f := u) (fun x _ => hu x) hzA]
  · have hsum : u (a+b) ≤ F a b := le_add_of_nonneg_right (hu _)
    by_cases h : a = b
    · subst b
      have hdiag : u (a+a) ≤ ∑ x ∈ A, u (x+x) :=
        single_le_sum (f := fun x => u (x+x)) (fun x _ => hu _) ha
      have hrow : F a a ≤ ∑ x ∈ A, ∑ y ∈ A, F x y :=
        (single_le_sum (fun y _ => hF a y) ha).trans
          (single_le_sum (f := fun x => ∑ y ∈ A, F x y)
            (fun x _ => sum_nonneg fun y _ => hF x y) ha)
      linarith
    · linarith [twoRows A F hF hs ha hb h]
  · have he : Nat.dist a b = z := by unfold Nat.dist; omega
    have hdiff : u z ≤ F a b := by
      rw [← he]
      exact le_add_of_nonneg_left (hu _)
    linarith [twoRows A F hF hs ha hb (by omega)]
  · have hhalf : u ((2*z) / 2) ≤ ∑ x ∈ A, u (x / 2) :=
      single_le_sum (f := fun x => u (x / 2)) (fun x _ => hu _) hd
    rw [show 2*z / 2 = z by omega] at hhalf
    linarith

/-- The endpoint row and column overlap once. The endpoint diagonal
supplies the missing copy, leaving the other high diagonals available. -/
private theorem endpoint (A : Finset ℕ) (h546 : 546 ∈ A) (u : ℕ → ℝ)
    (hu : ∀ n, 0 ≤ u n) :
    2 * (∑ x ∈ A, u (546+x)) +
      (∑ x ∈ A, if 273 < x ∧ x < 546 then u (x+x) else 0) ≤ cost A u := by
  have hrow (x : ℕ) :
      (if 273 < x ∧ x < 546 then u (x+x) else 0) +
        (u (546+x) + (if x = 546 then ∑ y ∈ A, u (546+y) else 0)) ≤
        u (x+x) + ∑ y ∈ A, u (x+y) := by
    by_cases hx : x = 546
    · simp [hx]
    rw [ite_eq_right hx, add_zero, Nat.add_comm 546 x]
    refine add_le_add ?_ (single_le_sum (f := fun y => u (x+y)) (fun y _ => hu _) h546)
    split
    · exact le_rfl
    · exact hu _
  have h := sum_le_sum (s := A) fun x _ => hrow x
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left h546, sum_add_distrib] at h
  have hu₁ : 0 ≤ ∑ x ∈ A, u x := sum_nonneg fun x _ => hu _
  have hu₂ : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, u (Nat.dist x y) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => hu _
  simp only [cost, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_add_distrib]
  linarith

/-- Charge the exceptional points in `P` separately and subtract the
endpoint sums and the other high diagonal terms outside the interval. -/
theorem cover_sharp (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hzero : w 0 = 0)
    (A : Finset ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 546) (h546 : 546 ∈ A)
    (P : Finset ℕ)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ P ∨ z ∈ A ∨
      (∃ a ∈ A, ∃ b ∈ A, a + b = z) ∨
      (∃ a ∈ A, ∃ b ∈ A, a + z = b) ∨ 2*z ∈ A) :
    2 * (∑ z ∈ Finset.Icc 1 546, w z) ≤
      2 * (∑ z ∈ P, w z) +
      (2 * (∑ x ∈ A, w x) + (∑ x ∈ A, w (x+x)) +
        ∑ x ∈ A, ∑ y ∈ A, (w (x+y) + w (Nat.dist x y))) +
      2 * (∑ x ∈ A, w (x / 2)) - 2 * (∑ x ∈ A, w (546+x)) -
      (∑ x ∈ A, if 273 < x ∧ x < 546 then w (x+x) else 0) := by
  let atom := fun z n : ℕ => if z = n then w n else 0
  let v : ℕ → ℝ := ∑ z ∈ Icc 1 546 \ P, atom z
  have hinterval : 2 * (∑ z ∈ Icc 1 546 \ P, w z) ≤ withHalves A v := by
    unfold v
    rw [map_sum, mul_sum]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨hzI,hzP⟩ := mem_sdiff.mp hz
    obtain ⟨hl,hr⟩ := mem_Icc.mp hzI
    have ha : ∀ n, 0 ≤ atom z n := by
      intro n
      unfold atom
      split <;> simp [hw]
    simpa only [atom, ite_true] using point A (atom z) ha z hl ((hcover z hl hr).resolve_left hzP)
  have hv (n : ℕ) : v n = if n ≤ 546 ∧ n ∉ P then w n else 0 := by
    simp only [v, atom]
    by_cases hn : n = 0
    · simp [hn, hzero]
    simp [show 1 ≤ n by omega]
  have ht (n : ℕ) : 0 ≤ (w - v) n := by
    rw [Pi.sub_apply, hv]
    split <;> simp [hw]
  have hout (n : ℕ) (hn : 546 < n) : (w - v) n = w n := by
    rw [Pi.sub_apply, hv, ite_eq_right (fun h => hn.not_ge h.1), sub_zero]
  have hrow : (∑ x ∈ A, (w - v) (546+x)) = ∑ x ∈ A, w (546+x) := by
    refine sum_congr rfl fun x hx => hout _ ?_
    have := (hA x hx).1
    omega
  have hdiag : (∑ x ∈ A, if 273 < x ∧ x < 546 then (w - v) (x+x) else 0) =
      ∑ x ∈ A, if 273 < x ∧ x < 546 then w (x+x) else 0 := by
    refine sum_congr rfl fun x _ => ?_
    split
    · exact hout _ (by omega)
    · rfl
  have hhalf : (∑ x ∈ A, v (x / 2)) ≤ ∑ x ∈ A, w (x / 2) :=
    sum_le_sum fun x _ => sub_nonneg.mp (ht (x / 2))
  have hend := endpoint A h546 (w - v) ht
  rw [hrow, hdiag, map_sub] at hend
  change 2 * (∑ z ∈ Icc 1 546 \ P, w z) ≤ cost A v + 2 * (∑ x ∈ A, v (x / 2)) at hinterval
  have hP : (∑ z ∈ Icc 1 546 ∩ P, w z) ≤ ∑ z ∈ P, w z :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun z _ _ => hw z)
  rw [← sum_inter_add_sum_sdiff (Icc 1 546) P w, mul_add]
  simp only [cost, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hinterval hend
  linarith only [hinterval, hhalf, hend, hP]

/-- Charge the exceptional points in `P` separately. The class containing
the endpoint need only cover the remaining points of the interval. -/
theorem cover_missing (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hzero : w 0 = 0)
    (hh : ∀ x : ℕ, x ≤ 546 → w (x / 2) ≤ 1 + w (546+x))
    (A : Finset ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 546) (h546 : 546 ∈ A)
    (P : Finset ℕ)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ P ∨ z ∈ A ∨
      (∃ a ∈ A, ∃ b ∈ A, a + b = z) ∨
      (∃ a ∈ A, ∃ b ∈ A, a + z = b) ∨ 2*z ∈ A) :
    2 * (∑ z ∈ Finset.Icc 1 546, w z) ≤
      2 * (∑ z ∈ P, w z) +
      (2 * (∑ x ∈ A, w x) + 2 * (A.card : ℝ) + (∑ x ∈ A, w (x+x)) +
      ∑ x ∈ A, ∑ y ∈ A, (w (x+y) + w (Nat.dist x y))) := by
  have hhalf : (∑ x ∈ A, w (x / 2)) ≤ (A.card : ℝ) + ∑ x ∈ A, w (546+x) := by
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := A) (fun x hx => hh x (hA x hx).2)
  have hdiag : 0 ≤ ∑ x ∈ A, if 273 < x ∧ x < 546 then w (x+x) else 0 :=
    sum_nonneg fun x _ => ite_nonneg (hw _) le_rfl
  linarith only [cover_sharp w hw hzero A hA h546 P hcover, hhalf, hdiag]

/-- A weighted bound for a covering class containing the endpoint. -/
theorem cover (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hzero : w 0 = 0)
    (hh : ∀ x : ℕ, x ≤ 546 → w (x / 2) ≤ 1 + w (546+x))
    (A : Finset ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 546) (h546 : 546 ∈ A)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ A ∨
      (∃ a ∈ A, ∃ b ∈ A, a + b = z) ∨
      (∃ a ∈ A, ∃ b ∈ A, a + z = b) ∨ 2*z ∈ A) :
    2 * (∑ z ∈ Finset.Icc 1 546, w z) ≤
      2 * (∑ x ∈ A, w x) + 2 * (A.card : ℝ) + (∑ x ∈ A, w (x+x)) +
      ∑ x ∈ A, ∑ y ∈ A, (w (x+y) + w (Nat.dist x y)) := by
  simpa only [sum_empty, mul_zero, zero_add] using
    cover_missing w hw hzero hh A hA h546 ∅ (fun z hl hr => Or.inr (hcover z hl hr))

end ClassicalSchur.TerminalWeight546
