/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalSaturation546

/-!
# A parity constraint for saturated terminal classes

The 136 odd numbers strictly above 273 must each be terminal or blocked
by an opposite-parity pair. The endpoint 546 contributes only one potential
high value per odd terminal site, including a site itself when it is high.
-/

namespace ClassicalSchur.TerminalParity546
open Finset TerminalSaturation546

def odds (B : Finset ℕ) := B.filter (fun x => x % 2 = 1)
def evens (B : Finset ℕ) := B.filter (fun x => x % 2 = 0)
def highOdds : Finset ℕ := (Icc 274 545).filter (fun x => x % 2 = 1)

set_option maxRecDepth 4096 in
theorem highOdds_card : highOdds.card = 136 := by decide

/-- A high-odd coverage condition forces an odd/even product bound. -/
theorem cover (B : Finset ℕ) (ht : 546 ∈ B) (hB : ∀ x ∈ B, x ≤ 546)
    (hc : ∀ z ∈ highOdds, z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b)) :
    136 ≤ (odds B).card * (2 * (evens B).card - 1) := by
  classical
  let R := odds B
  let E := evens B
  let F := E.erase 546
  let P := R ×ˢ F
  let U := (R.image (fun x => if 274 ≤ x then x else 546 - x)) ∪
    (P.image (fun p => p.1 + p.2)) ∪
    (P.image (fun p => max p.1 p.2 - min p.1 p.2))
  have hE : 546 ∈ E := by simp [E, evens, ht]
  have hsub : highOdds ⊆ U := by
    intro z hz
    have hz' : 274 ≤ z ∧ z ≤ 545 ∧ z % 2 = 1 := by
      simpa [highOdds, and_assoc] using hz
    rcases hc z hz with hzB | ⟨a,ha,b,hb,hab⟩ | ⟨a,ha,b,hb,hab⟩
    · have : z ∈ R := by simp [R, odds, hzB, hz'.2.2]
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨z,this,by simp [hz'.1]⟩))
    · have habp : (a % 2 = 1 ∧ b % 2 = 0) ∨ (b % 2 = 1 ∧ a % 2 = 0) := by omega
      rcases habp with ⟨ho,he⟩ | ⟨ho,he⟩
      · have haR : a ∈ R := by simp [R, odds, ha, ho]
        have hbF : b ∈ F := by simp [F, E, evens, hb, he, show b ≠ 546 by omega]
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨haR,hbF⟩,hab⟩))
      · have hbR : b ∈ R := by simp [R, odds, hb, ho]
        have haF : a ∈ F := by simp [F, E, evens, ha, he, show a ≠ 546 by omega]
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hbR,haF⟩,by omega⟩))
    · have habp : (a % 2 = 1 ∧ b % 2 = 0) ∨ (b % 2 = 1 ∧ a % 2 = 0) := by omega
      rcases habp with ⟨ho,he⟩ | ⟨ho,he⟩
      · have haR : a ∈ R := by simp [R, odds, ha, ho]
        by_cases hbtop : b = 546
        · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨a,haR,by split <;> omega⟩))
        · have hbF : b ∈ F := by simp [F, E, evens, hb, he, hbtop]
          exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨haR,hbF⟩,by simp; omega⟩)
      · have hbR : b ∈ R := by simp [R, odds, hb, ho]
        have haF : a ∈ F := by simp [F, E, evens, ha, he, show a ≠ 546 by have := hB b hb; omega]
        exact mem_union_right _ (mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hbR,haF⟩,by simp; omega⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_union_le (R.image (fun x => if 274 ≤ x then x else 546 - x)) (P.image (fun p => p.1 + p.2))
  have h3 := card_image_le (s := R) (f := fun x => if 274 ≤ x then x else 546 - x)
  have h4 := card_image_le (s := P) (f := fun p => p.1 + p.2)
  have h5 := card_image_le (s := P) (f := fun p => max p.1 p.2 - min p.1 p.2)
  have hf : F.card + 1 = E.card := by have := card_erase_add_one hE; simpa [F] using this
  have hp : P.card = R.card * F.card := card_product _ _
  rw [highOdds_card] at hcard
  change 136 ≤ R.card * (2 * E.card - 1)
  rw [hp] at h4 h5
  have he : 2 * E.card - 1 = 2 * F.card + 1 := by omega
  rw [he]
  nlinarith

/-- Saturation supplies the coverage condition, without needing properness. -/
theorem saturated_card (c : Word) (hs : Saturated c) :
    136 ≤ (odds (sites c (c 546))).card * (2 * (evens (sites c (c 546))).card - 1) := by
  apply cover (sites c (c 546))
  · simp [mem_sites]
  · intro x hx
    exact (mem_sites.mp hx).2.1
  · intro z hz
    have hz' : 274 ≤ z ∧ z ≤ 545 ∧ z % 2 = 1 := by
      simpa [highOdds, and_assoc] using hz
    rcases hs z (by omega) (by omega) with hc | ⟨a,ha,b,hb,hab⟩ | ⟨a,ha,b,hb,hab⟩ | hdouble
    · left
      exact mem_sites.mpr ⟨by omega, by omega, hc⟩
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab⟩)
    · exact Or.inr (Or.inr ⟨a,ha,b,hb,hab⟩)
    · have := (mem_sites.mp hdouble).2.1
      omega

theorem parity_partition (B : Finset ℕ) : (odds B).card + (evens B).card = B.card := by
  have h := card_filter_add_card_filter_not (s := B) (fun x => x % 2 = 1)
  have he : B.filter (fun x => ¬ x % 2 = 1) = evens B := by
    ext x
    simp only [mem_filter, evens]
    constructor <;> intro ⟨hx, hp⟩ <;> refine ⟨hx, ?_⟩ <;> omega
  simpa [odds, evens] using h

/-- Saturation forces at least three sites of each parity if there are at most 35. -/
theorem saturated_parity_of_card_le_35 (c : Word) (hs : Saturated c)
    (hk : (sites c (c 546)).card ≤ 35) :
    3 ≤ (odds (sites c (c 546))).card ∧ 3 ≤ (evens (sites c (c 546))).card := by
  have hc := saturated_card c hs
  have hp := parity_partition (sites c (c 546))
  have hm : 546 ∈ evens (sites c (c 546)) := by simp [evens, mem_sites]
  have he : 1 ≤ (evens (sites c (c 546))).card := card_pos.mpr ⟨546, hm⟩
  have hs' : 2 * (evens (sites c (c 546))).card - 1 + 1 =
      2 * (evens (sites c (c 546))).card := by omega
  constructor <;> by_contra h <;> nlinarith

/-- At most 26 terminal sites forces at least four sites of each parity. -/
theorem saturated_parity_of_card_le_26 (c : Word) (hs : Saturated c)
    (hk : (sites c (c 546)).card ≤ 26) :
    4 ≤ (odds (sites c (c 546))).card ∧ 4 ≤ (evens (sites c (c 546))).card := by
  have hc := saturated_card c hs
  have hp := parity_partition (sites c (c 546))
  have hm : 546 ∈ evens (sites c (c 546)) := by simp [evens, mem_sites]
  have he : 1 ≤ (evens (sites c (c 546))).card := card_pos.mpr ⟨546, hm⟩
  have hs' : 2 * (evens (sites c (c 546))).card - 1 + 1 =
      2 * (evens (sites c (c 546))).card := by omega
  constructor <;> by_contra h <;> nlinarith

end ClassicalSchur.TerminalParity546
