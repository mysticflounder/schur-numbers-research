/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib

/-! A high-site count for arbitrary endpoints. The size-26 argument uses it at 546. -/

namespace ClassicalSchur.TerminalParity1779
open Finset

/-- Every site belongs to the class or adding it produces a Schur triple. -/
def Covered (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ z : ℕ, 1 ≤ z → z ≤ N →
    z ∈ A ∨
    (∃ a ∈ A, ∃ b ∈ A, a + b = z) ∨
    (∃ a ∈ A, ∃ b ∈ A, a + z = b) ∨
    2 * z ∈ A

/-- Terminal sites strictly above half the endpoint, excluding the endpoint. -/
def highSites (N : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (A.erase N).filter fun x => N / 2 < x

/-- Count only sums with no endpoint and at least one low summand. -/
theorem high_capacity {N : ℕ} {A : Finset ℕ} (hN : N ∈ A)
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (hb : Covered N A) :
    let h := (highSites N A).card
    let e := (A.filter fun x => x % 2 = 0).card
    2 * N + h * (h + 1) ≤ 2 * (A.card * A.card) + 2 * e := by
  classical
  dsimp only
  let L := A.filter fun x => x ≤ N / 2
  let H := highSites N A
  let E := A.filter fun x => x % 2 = 0
  let S := L.sym2.image (Sym2.lift ⟨(· + ·), Nat.add_comm⟩) ∪
    (L ×ˢ H).image fun p => p.1 + p.2
  let D := (A.offDiag.image Sym2.mk.uncurry).image (Sym2.lift ⟨Nat.dist, Nat.dist_comm⟩)
  have htop := (hA N hN).1
  have hcov : Icc 1 N ⊆ A ∪ S ∪ D ∪ E.image (· / 2) := by
    intro z hz
    obtain ⟨hz₁, hzN⟩ := mem_Icc.mp hz
    rcases hb z hz₁ hzN with hz | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩ | hz
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hz))
    · have cross (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hxL : x ≤ N / 2)
          (hyH : N / 2 < y) (hxy : x + y = z) : z ∈ S := by
        have hxpos := (hA x hx).1
        exact mem_union_right _ (mem_image.mpr ⟨(x, y), mem_product.mpr
          ⟨mem_filter.mpr ⟨hx, hxL⟩, mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, hy⟩, hyH⟩⟩,
          hxy⟩)
      refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      by_cases haL : a ≤ N / 2
      · by_cases hbL : b ≤ N / 2
        · exact mem_union_left _ (mem_image.mpr ⟨Sym2.mk a b,
            Finset.mk_mem_sym2_iff.mpr ⟨mem_filter.mpr ⟨ha, haL⟩,
              mem_filter.mpr ⟨hb, hbL⟩⟩, he⟩)
        · exact cross a b ha hb haL (by omega) he
      · exact cross b a hb ha (by omega) (by omega) (by omega)
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨Sym2.mk a b, ?_, ?_⟩))
      · exact mem_image.mpr ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, by omega⟩, rfl⟩
      · change Nat.dist a b = z
        unfold Nat.dist
        omega
    · exact mem_union_right _ (mem_image.mpr ⟨2 * z, mem_filter.mpr ⟨hz, by omega⟩, by omega⟩)
  have hsize : L.card + H.card + 1 = A.card := by
    have hf : (A.erase N).filter (fun x => x ≤ N / 2) = L := by
      ext x
      simp only [mem_filter, mem_erase, L]
      constructor
      · exact fun hx => ⟨hx.1.2, hx.2⟩
      · exact fun hx => ⟨⟨by omega, hx.1⟩, hx.2⟩
    have hpart := card_filter_add_card_filter_not (s := A.erase N) (fun x => x ≤ N / 2)
    rw [hf, card_erase_of_mem hN] at hpart
    have hpos := card_pos.mpr ⟨N, hN⟩
    simp only [not_le] at hpart
    change L.card + H.card = A.card - 1 at hpart
    omega
  have hs : 2 * S.card ≤ L.card * (L.card + 1) + 2 * (L.card * H.card) := by
    have hu := card_union_le (L.sym2.image (Sym2.lift ⟨(· + ·), Nat.add_comm⟩))
      ((L ×ˢ H).image fun p => p.1 + p.2)
    have h₁ := card_image_le (s := L.sym2) (f := Sym2.lift ⟨(· + ·), Nat.add_comm⟩)
    have h₂ := card_image_le (s := L ×ˢ H) (f := fun p => p.1 + p.2)
    rw [card_sym2] at h₁
    rw [card_product] at h₂
    have hchoose := Nat.two_mul_choose_two (L.card + 1)
    rw [show L.card + 1 - 1 = L.card by omega, Nat.mul_comm (L.card + 1)] at hchoose
    change S.card ≤ _ at hu
    omega
  have hd : 2 * D.card + A.card ≤ A.card * A.card := by
    have hi : D.card ≤ (A.offDiag.image Sym2.mk.uncurry).card := card_image_le
    have hp := Sym2.two_mul_card_image_offDiag A
    rw [offDiag_card] at hp
    have hle : A.card ≤ A.card * A.card := by
      simpa using Nat.mul_le_mul_left A.card (card_pos.mpr ⟨N, hN⟩)
    omega
  have hcover := card_le_card hcov
  rw [Nat.card_Icc, show N + 1 - 1 = N by omega] at hcover
  have h₁ := card_union_le A S
  have h₂ := card_union_le (A ∪ S) D
  have h₃ := card_union_le (A ∪ S ∪ D) (E.image (· / 2))
  have he : (E.image (· / 2)).card ≤ E.card := card_image_le
  have hpolynomial : L.card * (L.card + 1) + 2 * (L.card * H.card) +
      H.card * (H.card + 1) + A.card = A.card * A.card := by
    rw [← hsize]
    ring
  change 2 * N + H.card * (H.card + 1) ≤ 2 * (A.card * A.card) + 2 * E.card
  omega

end ClassicalSchur.TerminalParity1779
