/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalGeometric546
import ClassicalSchur.TerminalLowPairDeficit546

/-! Geometric refinement of the high-site blocking cover. -/

namespace ClassicalSchur.TerminalGeometricCoverage546
open Finset TerminalHighLow546 TerminalLowPairDeficit546 TerminalGeometric546

noncomputable def smallPrimary (H L : Finset ℕ) : Finset ℕ := highLow H L
noncomputable def smallExtra (H C : Finset ℕ) : Finset ℕ :=
  (doublePairs H C).image fun p => p.1 - p.2
noncomputable def largePrimary (H C : Finset ℕ) : Finset ℕ :=
  (singlePairs H C).image fun p => if p.1 + p.2 ≤ 545 then p.1 + p.2 else p.1 - p.2

noncomputable def refinedCover (C H L : Finset ℕ) : Finset ℕ :=
  (((usefulLowSums C L ∪ C.image (546 - ·)) ∪ smallPrimary H L) ∪
    smallExtra H C) ∪ largePrimary H C

/-- On the high target interval, each old blocker has a refined representative. -/
theorem covering_refined (C H : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272)
    (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545) :
    let L := C.filter (· ≤ 135)
    ∀ z ∈ Icc 274 545, z ∈ covering C H L → z ∈ refinedCover C H L := by
  let L := C.filter (· ≤ 135)
  dsimp only
  intro z hz hm
  have hz' := mem_Icc.mp hz
  change z ∈ ((lowSums C L ∪ C.image (546 - ·)) ∪ highLow H C) ∪ highLowExtra H L at hm
  rcases mem_union.mp hm with hm | hm
  · rcases mem_union.mp hm with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_left _ (mem_filter.mpr ⟨hm,hz'.1⟩))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hm)))
    · obtain ⟨⟨a,c⟩, hp, he⟩ := mem_image.mp hm
      obtain ⟨ha,hc'⟩ := mem_product.mp hp
      by_cases hs : c ≤ 135
      · have hL : c ∈ L := mem_filter.mpr ⟨hc',hs⟩
        have hi : z ∈ smallPrimary H L :=
          mem_image.mpr ⟨(a,c), mem_product.mpr ⟨ha,hL⟩, he⟩
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ hi))
      · have hcRange : 136 ≤ c ∧ c ≤ 272 := by have := hc c hc'; omega
        have hv : (274 ≤ a+c ∧ a+c ≤ 545) ∨
            (274 ≤ a-c ∧ a-c ≤ 545) := by
          by_cases hs' : a+c ≤ 545 <;> simp [hs'] at he <;> omega
        have hp' := mem_singlePairs ha hc' hcRange (hh a ha) hv
        have hi : z ∈ largePrimary H C := mem_image.mpr ⟨(a,c),hp',he⟩
        exact mem_union_right _ hi
  · obtain ⟨⟨a,c⟩, hp, he⟩ := mem_image.mp hm
    obtain ⟨ha,hL⟩ := mem_product.mp hp
    have hc' : c ∈ C := (mem_filter.mp hL).1
    have hs : c ≤ 135 := (mem_filter.mp hL).2
    by_cases haSum : a+c ≤ 545
    · have hp' := mem_doublePairs ha hc' hs haSum (by omega : 274 ≤ a-c)
      have hi : z ∈ smallExtra H C := mem_image.mpr ⟨(a,c),hp',he⟩
      exact mem_union_left _ (mem_union_right _ hi)
    · have hi : z ∈ smallPrimary H L :=
        mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ha,hL⟩,by simpa [haSum] using he⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ hi))

set_option maxRecDepth 4096 in
/-- The original high-interval coverage budget with the geometric and low-pair
    deficits retained as explicit nonnegative terms. -/
theorem coverage_bound (C H : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b)) :
    let L := C.filter (· ≤ 135)
    let U := C.filter (fun c => 136 ≤ c ∧ c ≤ 272)
    (272 - H.card) + (badPairs C L).card +
      (∑ c ∈ L, (H.card - (272 - 2*c))) +
      (∑ c ∈ U, (H.card - 2*(272-c))) + Nat.choose (L.card + 1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card + 1) 2 := by
  let L := C.filter (· ≤ 135)
  let U := C.filter (fun c => 136 ≤ c ∧ c ≤ 272)
  have hL : L ⊆ C := filter_subset _ _
  have hpart : L.card + U.card = C.card := by
    have hf := card_filter_add_card_filter_not (s := C) (fun c => c ≤ 135)
    have heq : C.filter (fun c => ¬ c ≤ 135) = U := by
      ext c
      simp only [mem_filter, U]
      constructor
      · intro ⟨hc',hnot⟩
        have hc'' := hc c hc'
        exact ⟨hc',by omega⟩
      · intro ⟨hc',hr⟩
        exact ⟨hc',by omega⟩
    rw [heq] at hf
    exact hf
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
  have hdouble := doublePairs_card_deficit H C
  have hsingle := singlePairs_card_deficit H C
  change (doublePairs H C).card + (∑ c ∈ L, (H.card - (272 - 2*c))) ≤ L.card * H.card at hdouble
  change (singlePairs H C).card + (∑ c ∈ U, (H.card - 2*(272-c))) ≤ U.card * H.card at hsingle
  change (272 - H.card) ≤ (refinedCover C H L).card at hcovercard
  dsimp only [refinedCover] at hcovercard
  change (272 - H.card) + (badPairs C L).card +
    (∑ c ∈ L, (H.card - (272 - 2*c))) +
    (∑ c ∈ U, (H.card - 2*(272-c))) + Nat.choose (L.card + 1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card + 1) 2
  have hmul := congrArg (fun n : ℕ => H.card * n) hpart
  nlinarith

end ClassicalSchur.TerminalGeometricCoverage546
