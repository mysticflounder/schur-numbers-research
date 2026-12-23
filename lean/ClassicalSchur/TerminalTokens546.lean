/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib

/-!
# Integer token cover for a class containing 546

Every site below 546 other than 273 is covered by a member, a complement,
half of an even member, a positive difference, or a sum. Occurrences are
counted separately, so repeated sums of two low members can be deducted.
This is the counting step in
`research/obstruction-closure-matrix/small-certificate/README.md`.
No property of the weight is used beyond its values being natural numbers.
-/

namespace ClassicalSchur.TerminalTokens546
open Finset

/-- Unordered pairs of low members, doubles included. -/
def lowPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 ≤ p.2 ∧ p.2 < 273

/-- Pairs with a high member whose sum stays below 546. -/
def highPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2 ∧ 273 < p.2 ∧ p.1 + p.2 < 546

def ltPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2

theorem ltPairs_card (A : Finset ℕ) :
    2 * (ltPairs A).card + A.card = A.card * A.card := by
  have h := card_filter_add_card_filter_not (s := A ×ˢ A) (fun p => p.1 < p.2)
  have h' := card_filter_add_card_filter_not
    (s := (A ×ˢ A).filter fun p => ¬ p.1 < p.2) (fun p => p.2 < p.1)
  have e1 : (((A ×ˢ A).filter fun p => ¬ p.1 < p.2).filter fun p => p.2 < p.1).card =
      (ltPairs A).card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [ltPairs, mem_filter, mem_product] at hp ⊢
      tauto
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
    · rintro ⟨a, b⟩ hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [ltPairs, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, hp.2⟩
  have e2 : (((A ×ˢ A).filter fun p => ¬ p.1 < p.2).filter fun p => ¬ p.2 < p.1).card =
      A.card := by
    refine (card_bij (fun x _ => (x, x)) ?_ ?_ ?_).symm
    · intro x hx
      simp [hx]
    · intro x _ y _ h
      exact (Prod.mk.inj h).1
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product] at hp
      have : a = b := by omega
      exact ⟨a, hp.1.1.1, by rw [this]⟩
  rw [card_product] at h
  change (ltPairs A).card + _ = _ at h
  omega

/-- The number of low representations of `z`. -/
def lowRep (A : Finset ℕ) (z : ℕ) : ℕ :=
  ((lowPairs A).filter fun p => p.1 + p.2 = z).card

private theorem fiber {ι : Type*} (S : Finset ι) (g : ι → ℕ) (w : ℕ → ℕ)
    (I : Finset ℕ) :
    ∑ z ∈ I, (S.filter fun s => g s = z).card * w z ≤ ∑ s ∈ S, w (g s) := by
  classical
  have h (z : ℕ) : (S.filter fun s => g s = z).card * w z =
      ∑ s ∈ S, if g s = z then w (g s) else 0 := by
    rw [← sum_filter, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
  simp only [h]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [sum_ite_eq]
  split <;> simp

private theorem pos {ι : Type*} {S : Finset ι} {g : ι → ℕ} {z : ℕ} (s : ι)
    (hs : s ∈ S) (hg : g s = z) : 1 ≤ (S.filter fun s => g s = z).card :=
  card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hg⟩⟩

theorem cover (w : ℕ → ℕ) (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h273 : 273 ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) :
    let A := B.erase 546
    (∑ z ∈ (Icc 1 545).erase 273, w z) +
        ∑ z ∈ Icc 1 545, (lowRep A z - 1) * w z ≤
      (∑ x ∈ A, w x) + (∑ x ∈ A, w (546 - x)) +
      (∑ x ∈ A.filter (fun x => x % 2 = 0), w (x / 2)) +
      (∑ p ∈ ltPairs A, w (p.2 - p.1)) +
      (∑ p ∈ lowPairs A, w (p.1 + p.2)) +
      ∑ p ∈ highPairs A, w (p.1 + p.2) := by
  intro A
  have mem {x : ℕ} (hx : x ∈ B) (h : x ≤ 545) : x ∈ A :=
    mem_erase.mpr ⟨by omega, hx⟩
  have ne {x : ℕ} (hx : x ∈ B) : x ≠ 273 := fun h => h273 (h ▸ hx)
  have f1 := fiber A (fun x => x) w (Icc 1 545)
  have f2 := fiber A (fun x => 546 - x) w (Icc 1 545)
  have f3 := fiber (A.filter fun x => x % 2 = 0) (fun x => x / 2) w (Icc 1 545)
  have f4 := fiber (ltPairs A) (fun p => p.2 - p.1) w (Icc 1 545)
  have f5 := fiber (lowPairs A) (fun p => p.1 + p.2) w (Icc 1 545)
  have f6 := fiber (highPairs A) (fun p => p.1 + p.2) w (Icc 1 545)
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add f1 f2) f3) f4) f5) f6)
  have hm : (273 : ℕ) ∈ Icc 1 545 := by simp
  have split : ∑ z ∈ (Icc 1 545).erase 273, w z =
      ∑ z ∈ Icc 1 545, (if z = 273 then 0 else 1) * w z := by
    rw [← sum_erase (Icc 1 545) (a := 273) (by simp)]
    exact sum_congr rfl fun z hz => by simp [(mem_erase.mp hz).1]
  rw [split]
  simp only [← sum_add_distrib, ← add_mul]
  refine sum_le_sum fun z hz => Nat.mul_le_mul_right _ ?_
  obtain ⟨hl, hu⟩ := mem_Icc.mp hz
  change _ + (((lowPairs A).filter fun p => p.1 + p.2 = z).card - 1) ≤ _
  by_cases h : z = 273
  · simp only [h, ite_true]
    omega
  simp only [h, ite_false]
  suffices hone : 1 ≤ (A.filter fun x => x = z).card +
      (A.filter fun x => 546 - x = z).card +
      ((A.filter fun x => x % 2 = 0).filter fun x => x / 2 = z).card +
      ((ltPairs A).filter fun p => p.2 - p.1 = z).card +
      ((lowPairs A).filter fun p => p.1 + p.2 = z).card +
      ((highPairs A).filter fun p => p.1 + p.2 = z).card by omega
  have sums {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≤ b) (hs : a + b = z) :
      1 ≤ ((lowPairs A).filter fun p => p.1 + p.2 = z).card +
        ((highPairs A).filter fun p => p.1 + p.2 = z).card := by
    have ba := hB a ha
    have nb := ne hb
    have ma := mem ha (by omega)
    have mb := mem hb (by omega)
    by_cases hlow : b < 273
    · have := pos (S := lowPairs A) (g := fun p : ℕ × ℕ => p.1 + p.2) (a, b)
        (mem_filter.mpr ⟨mem_product.mpr ⟨ma, mb⟩, hab, hlow⟩) hs
      omega
    · have := pos (S := highPairs A) (g := fun p : ℕ × ℕ => p.1 + p.2) (a, b)
        (mem_filter.mpr ⟨mem_product.mpr ⟨ma, mb⟩, by dsimp only; omega⟩) hs
      omega
  rcases hcover z hl (by omega) with hz | ⟨a, ha, b, hb, hs⟩ | ⟨a, ha, b, hb, hs⟩ | hd
  · have := pos (g := fun x : ℕ => x) z (mem hz hu) rfl
    omega
  · rcases le_total a b with hab | hab
    · have := sums ha hb hab hs
      omega
    · have := sums hb ha hab (by omega)
      omega
  · have ba := hB a ha
    have bb := hB b hb
    have ma := mem ha (by omega)
    by_cases he : b = 546
    · have := pos (g := fun x : ℕ => 546 - x) (z := z) a ma (by omega)
      omega
    · have := pos (S := ltPairs A) (g := fun p : ℕ × ℕ => p.2 - p.1) (z := z) (a, b)
        (mem_filter.mpr ⟨mem_product.mpr ⟨ma, mem hb (by omega)⟩, by dsimp only; omega⟩) (by dsimp only; omega)
      omega
  · have bd := hB _ hd
    have := pos (S := A.filter fun x => x % 2 = 0) (g := fun x : ℕ => x / 2) (z := z) (2 * z)
      (mem_filter.mpr ⟨mem hd (by omega), by omega⟩) (by omega)
    omega

end ClassicalSchur.TerminalTokens546
