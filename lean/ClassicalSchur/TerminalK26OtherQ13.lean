/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalNo710
import ClassicalSchur.TerminalK26OtherQ13Tree.All

/-! Exclusion of the size 26 terminal profile with 13 high sites, 6 odd low sites, and 13 odd high sites. -/
namespace ClassicalSchur.TerminalK26OtherQ13
open Finset ClassicalSchur.Terminal710 ClassicalSchur.TerminalSaturation546
open ClassicalSchur.TerminalTokens546

def root1 : List Cell := [⟨1,271,6⟩,⟨2,272,6⟩,⟨275,545,13⟩]
def Profile13 (B : Finset ℕ) : Prop :=
  let A := B.erase 546
  (A.filter fun x => x < 273 ∧ x % 2 = 1).card = 6 ∧
  (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 6 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 1).card = 13 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 0).card = 0

theorem checked1 : checkRows db 1024 = true := by
  decide +kernel
theorem quota_le_q1 (i : Nat) (hi : i < 1024) :
    quota (entry db i) ≤ ∑ z ∈ (Icc 1 545).erase 273,
      price (parity (entry db i)) (mask (entry db i)) z := by
  have aux (n : Nat) (h : checkRows db n = true) (j : Nat) (hj : j < n) :
      checkRow (entry db j) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (checkRows db n && checkRow (entry db n)) = true at h
      rw [Bool.and_eq_true] at h
      by_cases hnj : n = j
      · exact hnj ▸ h.2
      · exact ih h.1 (by omega)
  have h := aux 1024 checked1 i hi
  have force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
  simp only [checkRow, force_eq, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  have H : ((range 546).erase 273).erase 0 = (Icc 1 545).erase 273 := by
    ext x
    simp
    omega
  rcases h with h | h
  · rw [h]
    exact Nat.zero_le _
  rwa [tally_eq, H] at h

theorem root_fits1 {A : Finset Nat} (hA : A ⊆ Icc 1 545) (h273 : 273 ∉ A)
    (h₁ : (A.filter fun x => x < 273 ∧ x % 2 = 1).card = 6)
    (h₂ : (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 6)
    (h₃ : (A.filter fun x => x > 273 ∧ x % 2 = 1).card = 13)
    (h₄ : (A.filter fun x => x > 273 ∧ x % 2 = 0).card = 0) :
    Fits root1 A := by
  let L₁ := A.filter fun x => x < 273 ∧ x % 2 = 1
  let L₀ := A.filter fun x => x < 273 ∧ x % 2 = 0
  let H₁ := A.filter fun x => x > 273 ∧ x % 2 = 1
  let H₀ := A.filter fun x => x > 273 ∧ x % 2 = 0
  have ha : L₁ ∪ (L₀ ∪ (H₁ ∪ (H₀ ∪ ∅))) = A := by
    ext x
    simp only [L₁, L₀, H₁, H₀, mem_union, mem_filter, notMem_empty, or_false]
    by_cases hx : x ∈ A
    · have hne : x ≠ 273 := by rintro rfl; contradiction
      simp only [hx, true_and, iff_true]
      omega
    · simp [hx]
  have hz : H₀ = ∅ := Finset.card_eq_zero.mp h₄
  simp only [hz, union_empty] at ha
  have hb : L₁ ∪ (L₀ ∪ (H₁ ∪ ∅)) = A := by simpa using ha
  rw [← hb]
  refine .cons h₁ ?_ ?_ (.cons h₂ ?_ ?_ (.cons h₃ ?_ (disjoint_empty_right _) .nil))
  all_goals
    first
    | intro x hx
      obtain ⟨h, hside, hpar⟩ := mem_filter.mp hx
      have := mem_Icc.mp (hA h)
      simp only [InCell]
      omega
    | apply disjoint_left.mpr
      intro x hx hy
      simp only [L₁, L₀, H₁, mem_filter, mem_union, notMem_empty, or_false] at hx hy
      omega

theorem noCoveredQ13 (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h273 : 273 ∉ B)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) : ¬ Profile13 B := by
  rintro ⟨h₁, h₂, h₃, h₄⟩
  have ha : B.erase 546 ⊆ Icc 1 545 := by
    intro x hx
    obtain ⟨hne, hm⟩ := mem_erase.mp hx
    obtain ⟨hlo, hhi⟩ := hB x hm
    exact mem_Icc.mpr ⟨hlo, by omega⟩
  have hr := root_fits1 ha (fun h => h273 (mem_erase.mp h).2) h₁ h₂ h₃ h₄
  refine closed (fun hf _ => split_fits hf) ?_ hr
  intro i hi S hf
  have hp := quota_le_q1 i hi
  have ht := TerminalTokens546.cover
    (price (parity (entry db i)) (mask (entry db i))) B hB h273 hc
  have bound := hp.trans ((Nat.le_add_right _ _).trans
    (ht.trans (capacity_bound hf (fun x hx => (hB x (mem_erase.mp hx).2).2) _ _)))
  have fe {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
  apply Bool.eq_false_iff.mpr
  simp only [kill, fe]
  exact fun h => Nat.not_lt_of_le bound (Nat.ble_eq.mp h)

#print axioms noCoveredQ13

end ClassicalSchur.TerminalK26OtherQ13
