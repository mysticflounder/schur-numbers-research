/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalJointGeometric546
import ClassicalSchur.TerminalOverlapEdgeCover

/-! Coverage with the actual high-site blocker deficits. -/
namespace ClassicalSchur.TerminalActualDeficitCoverage546
open Finset TerminalGeometric546 TerminalHighLow546 TerminalLowPairDeficit546
  TerminalGeometricCoverage546 TerminalOverlapEdgeCover

/-- Indexed productive pairs and the actual deficient incidences fit in the
    nominal high/low pair capacity. -/
theorem actual_pair_capacity (C H : Finset ℕ)
    (hh : ∀ b ∈ H, 274 ≤ b ∧ b ≤ 545) :
    let L := C.filter (· ≤ 135)
    let R := C \ L
    (doublePairs H C).card + (singlePairs H C).card +
      (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)) ≤
      H.card * (L.card + R.card) := by
  let L := C.filter (· ≤ 135)
  let R := C \ L
  let Gs := (H ×ˢ L).filter (fun p => 274+p.2 ≤ p.1 ∧ p.1+p.2 ≤ 545)
  let Gl := (H ×ˢ R).filter (fun p => p.1+p.2 ≤ 545 ∨ 274+p.2 ≤ p.1)
  have hds : doublePairs H C ⊆ Gs := by
    intro p hp
    obtain ⟨c,hc,hp⟩ := mem_biUnion.mp hp
    obtain ⟨a,ha,he⟩ := mem_image.mp hp
    have hp' : p = (a,c) := he.symm
    subst p
    have haH := (mem_inter.mp ha).1
    have haI := mem_Icc.mp (mem_inter.mp ha).2
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨haH,hc⟩,by omega⟩
  have hdl : singlePairs H C ⊆ Gl := by
    intro p hp
    obtain ⟨c,hc,hp⟩ := mem_biUnion.mp hp
    obtain ⟨a,ha,he⟩ := mem_image.mp hp
    have hp' : p = (a,c) := he.symm
    subst p
    have haH := (mem_inter.mp ha).1
    have hcC := (mem_filter.mp hc).1
    have hc' := (mem_filter.mp hc).2
    have hcR : c ∈ R := mem_sdiff.mpr ⟨hcC,by
      intro hL
      have := (mem_filter.mp hL).2
      omega⟩
    have haBounds := hh a haH
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨haH,hcR⟩, ?_⟩
    rcases mem_union.mp (mem_inter.mp ha).2 with ha | ha
    · have := mem_Icc.mp ha
      left
      omega
    · have := mem_Icc.mp ha
      right
      omega
  have hs := indexed_capacity H L (fun b c => 274+c ≤ b ∧ b+c ≤ 545)
  have hl := indexed_capacity H R (fun b c => b+c ≤ 545 ∨ 274+c ≤ b)
  change Gs.card + (∑ b ∈ H, (deficientSmall L b).card) = H.card*L.card at hs
  change Gl.card + (∑ b ∈ H, (deficientLarge R b).card) = H.card*R.card at hl
  have hs' := card_le_card hds
  have hl' := card_le_card hdl
  change (doublePairs H C).card + (singlePairs H C).card +
      (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)) ≤
      H.card * (L.card + R.card)
  rw [sum_add_distrib]
  nlinarith

set_option maxRecDepth 4096 in
/-- High-site coverage bounds the combined actual and low-pair deficits. -/
theorem coverage_actual_deficit (C H : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b)) :
    let L := C.filter (· ≤ 135)
    let R := C \ L
    (272-H.card) + (badPairs C L).card +
      (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)) +
      Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 := by
  let L := C.filter (· ≤ 135)
  let R := C \ L
  have hL : L ⊆ C := filter_subset _ _
  have hpart : L.card + R.card = C.card := by
    have h := card_sdiff_add_card_eq_card hL
    change R.card + L.card = C.card at h
    omega
  have ht : Icc 274 545 \ H ⊆ refinedCover C H L := by
    intro z hz
    have hz' := (mem_sdiff.mp hz).1
    have hb : z ∈ covering C H L := by
      rcases hcover z hz with ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
      · exact sum_block C H L hc hh (fun _ h => (mem_filter.mp h).2)
          (mem_Icc.mp hz') ha hb he
      · exact diff_block C H L hc hh (fun _ hx hl => mem_filter.mpr ⟨hx,hl⟩)
          (mem_Icc.mp hz') ha hb he
    exact covering_refined C H hc hh z hz' hb
  have hhsub : H ⊆ Icc 274 545 := fun x hx => mem_Icc.mpr (hh x hx)
  have htarget : (Icc 274 545 \ H).card = 272 - H.card := by
    rw [card_sdiff_of_subset hhsub]
    congr 1
  have hcovercard := card_le_card ht
  rw [htarget] at hcovercard
  have hu1 := card_union_le (((usefulLowSums C L ∪ C.image (546 - ·)) ∪
    smallPrimary H L) ∪ smallExtra H C) (largePrimary H C)
  have hu2 := card_union_le ((usefulLowSums C L ∪ C.image (546 - ·)) ∪
    smallPrimary H L) (smallExtra H C)
  have hu3 := card_union_le (usefulLowSums C L ∪ C.image (546 - ·)) (smallPrimary H L)
  have hu4 := card_union_le (usefulLowSums C L) (C.image (546 - ·))
  have href : (C.image (546 - ·)).card ≤ C.card := card_image_le
  have hprimary : (smallPrimary H L).card ≤ H.card * L.card :=
    card_image_le.trans_eq (card_product _ _)
  have hextra : (smallExtra H C).card ≤ (doublePairs H C).card := card_image_le
  have hlarge : (largePrimary H C).card ≤ (singlePairs H C).card := card_image_le
  have hlow := usefulLowSums_card C L hL
  have hpairs := actual_pair_capacity C H hh
  change (doublePairs H C).card + (singlePairs H C).card +
    (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)) ≤
      H.card * (L.card + R.card) at hpairs
  change (272-H.card) ≤ (refinedCover C H L).card at hcovercard
  dsimp only [refinedCover] at hcovercard
  change (272-H.card) + (badPairs C L).card +
    (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)) +
    Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2
  have hmul := congrArg (fun n : ℕ => H.card*n) hpart
  nlinarith

set_option maxRecDepth 4096 in
/-- The graph overlap bound follows from the actual-deficit coverage budget. -/
theorem coverage_overlap_bound (C H : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b)) :
    let L := C.filter (· ≤ 135)
    min L.card (C \ L).card * min H.card (max L.card (C \ L).card) ≤
      (C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2) -
        ((272-H.card) + Nat.choose (L.card+1) 2) := by
  let L := C.filter (· ≤ 135)
  let R := C \ L
  let slack := (C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2) -
    ((272-H.card) + Nat.choose (L.card+1) 2)
  have hLC : L ⊆ C := filter_subset _ _
  have hsmall : ∀ x ∈ L, x ≤ 135 := fun _ hx => (mem_filter.mp hx).2
  have hlarge : ∀ x ∈ C \ L, 136 ≤ x := by
    intro x hx
    have hxC := (mem_sdiff.mp hx).1
    have hxL := (mem_sdiff.mp hx).2
    have hn : ¬ x ≤ 135 := by intro h; exact hxL (mem_filter.mpr ⟨hxC,h⟩)
    omega
  have hb := coverage_actual_deficit C H hc hh hcover
  change (272-H.card) + (badPairs C L).card +
      (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)) +
      Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 at hb
  have hcapacity :
      (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)) +
      (badPairs C L).card ≤ slack := by
    dsimp [slack]
    omega
  exact overlap_from_deficit C L H slack hLC hsmall hlarge hcapacity

end ClassicalSchur.TerminalActualDeficitCoverage546

namespace ClassicalSchur.TerminalActualDeficitCoverage546
open Finset TerminalInsert546

set_option maxRecDepth 4096 in
/-- The full overlap inequality for any maximal sum-free set in `[1,546]`
    containing 546. -/
theorem set_overlap_bound (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B)) :
    let C := B.filter (· ≤ 272)
    let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
    let L := C.filter (· ≤ 135)
    min L.card (C \ L).card * min H.card (max L.card (C \ L).card) ≤
      (C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2) -
        ((272-H.card) + Nat.choose (L.card+1) 2) := by
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  have hmid : 273 ∉ B := by
    intro hm
    exact hs 273 hm 273 hm (by simpa using ht)
  have heq : B = insert 546 (C ∪ H) := by
    ext x
    constructor
    · intro hx
      have hbounds := hB x hx
      by_cases he : x = 546
      · exact mem_insert.mpr (Or.inl he)
      by_cases hl : x ≤ 272
      · exact mem_insert.mpr (Or.inr (mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)))
      have hne : x ≠ 273 := by intro he; subst x; exact hmid hx
      exact mem_insert.mpr (Or.inr (mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)))
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ht
      · rcases mem_union.mp hx with hx | hx <;> exact (mem_filter.mp hx).1
  have hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272 := by
    intro x hx
    exact ⟨(hB x (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545 := by
    intro x hx
    exact (mem_filter.mp hx).2
  have hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b) := by
    intro z hz
    have hzi := mem_Icc.mp (mem_sdiff.mp hz).1
    have hnot : z ∉ B := by
      intro hzB
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzB,hzi⟩)
    have hi := hmax z (by omega) (by omega) hnot
    rcases insertion_obstruction (fun x hx => (hB x hx).1) hs (show 1 ≤ z by omega) hi with
      ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩ | hd
    · exact Or.inl ⟨a,heq ▸ ha,b,heq ▸ hb,he⟩
    · exact Or.inr ⟨a,heq ▸ ha,b,heq ▸ hb,he⟩
    · have := (hB (2*z) hd).2
      omega
  exact coverage_overlap_bound C H hc hh hcover

end ClassicalSchur.TerminalActualDeficitCoverage546
