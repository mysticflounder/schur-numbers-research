/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalActualDeficitCoverage546

/-! Boundary-pair strengthening of the geometric overlap count. -/
namespace ClassicalSchur.TerminalBoundaryOverlap546
open Finset TerminalOverlapEdgeCover TerminalLowPairDeficit546
  TerminalActualDeficitCoverage546 TerminalInsert546

/-- Pairs inducing disjoint eligibility fibers, including boundary pairs. -/
def strongEdges (L R : Finset ℕ) : Finset (ℕ × ℕ) :=
  (L ×ˢ R).filter (fun p => 272 ≤ p.1+p.2)

/-- Cross pairs with sum 272 or 273. -/
def boundaryPairs (L R : Finset ℕ) : Finset (ℕ × ℕ) :=
  (L ×ˢ R).filter (fun p => 272 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 273)

/-- Actual deficient endpoints cover every strong edge at every high site. -/
theorem site_strong_count (L R : Finset ℕ) (b : ℕ) :
    (strongEdges L R).card ≤ max L.card R.card *
      ((deficientSmall L b).card + (deficientLarge R b).card) := by
  apply edge_cover_bound
  · intro p hp
    exact (mem_filter.mp hp).1
  · intro p hp
    have hp' := mem_filter.mp hp
    have hpLR := mem_product.mp hp'.1
    by_cases hc : 274+p.1 ≤ b ∧ b+p.1 ≤ 545
    · right
      apply mem_filter.mpr
      refine ⟨hpLR.2, ?_⟩
      omega
    · left
      exact mem_filter.mpr ⟨hpLR.1,hc⟩

/-- Summing strong edge covers across all high sites. -/
theorem summed_strong_count (L R H : Finset ℕ) :
    H.card * (strongEdges L R).card ≤ max L.card R.card *
      (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)) := by
  calc
    H.card * (strongEdges L R).card = ∑ _b ∈ H, (strongEdges L R).card := by simp
    _ ≤ ∑ b ∈ H, max L.card R.card *
          ((deficientSmall L b).card + (deficientLarge R b).card) := by
            exact sum_le_sum (fun b _ => site_strong_count L R b)
    _ = _ := by rw [mul_sum]

/-- Strong edges split into ordinary high edges and boundary pairs. -/
theorem strong_card (L R : Finset ℕ) :
    (strongEdges L R).card = (conflictEdges L R).card + (boundaryPairs L R).card := by
  have hs := card_filter_add_card_filter_not (s := strongEdges L R)
    (fun p => 274 ≤ p.1+p.2)
  have he : (strongEdges L R).filter (fun p => 274 ≤ p.1+p.2) = conflictEdges L R := by
    ext p
    simp only [strongEdges, conflictEdges, mem_filter]
    constructor
    · rintro ⟨⟨hm,_⟩,hh⟩
      exact ⟨hm,hh⟩
    · rintro ⟨hm,hh⟩
      exact ⟨⟨hm,by omega⟩,hh⟩
  have ht : (strongEdges L R).filter (fun p => ¬ 274 ≤ p.1+p.2) = boundaryPairs L R := by
    ext p
    simp only [strongEdges, boundaryPairs, mem_filter]
    constructor
    · rintro ⟨⟨hm,hl⟩,hn⟩
      exact ⟨hm,hl,by omega⟩
    · rintro ⟨hm,hl,hu⟩
      exact ⟨⟨hm,hl⟩,by omega⟩
  rw [he,ht] at hs
  omega

/-- Algebraic aggregation of strong-edge and low-pair losses. -/
theorem boundary_arithmetic (l r h e t d s : ℕ)
    (he : e+t ≤ l*r)
    (hd : h*(e+t) ≤ max l r*d)
    (hs : d+l*r ≤ s+e) :
    max l r*s ≥ max l r*min l r*min h (max l r) + t*max (max l r) h := by
  by_cases hl : l ≤ r
  · simp only [max_eq_right hl, min_eq_left hl] at *
    by_cases hh : h ≤ r
    · simp only [min_eq_left hh, max_eq_left hh]
      have hs' := Nat.mul_le_mul_left r hs
      have he' := Nat.mul_le_mul_left (r-h) he
      nlinarith
    · have hh' : r ≤ h := by omega
      simp only [min_eq_right hh', max_eq_right hh']
      have he' := Nat.mul_le_mul_left (h-r) he
      nlinarith
  · have hl' : r ≤ l := by omega
    simp only [max_eq_left hl', min_eq_right hl'] at *
    by_cases hh : h ≤ l
    · simp only [min_eq_left hh, max_eq_left hh]
      have hs' := Nat.mul_le_mul_left l hs
      have he' := Nat.mul_le_mul_left (l-h) he
      nlinarith
    · have hh' : l ≤ h := by omega
      simp only [min_eq_right hh', max_eq_right hh']
      have he' := Nat.mul_le_mul_left (h-l) he
      nlinarith

/-- Strong-edge coverage and bad low pairs imply the boundary refinement. -/
theorem boundary_from_deficit (C L H : Finset ℕ) (s : ℕ) (hLC : L ⊆ C)
    (hsmall : ∀ c ∈ L, c ≤ 135) (hlarge : ∀ d ∈ C \ L, 136 ≤ d)
    (hcapacity :
      (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge (C \ L) b).card)) +
      (badPairs C L).card ≤ s) :
    max L.card (C \ L).card * s ≥
      max L.card (C \ L).card * min L.card (C \ L).card *
        min H.card (max L.card (C \ L).card) +
      (boundaryPairs L (C \ L)).card * max (max L.card (C \ L).card) H.card := by
  let R := C \ L
  let e := (conflictEdges L R).card
  let t := (boundaryPairs L R).card
  let d := ∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)
  have he : e+t ≤ L.card*R.card := by
    have hsub : strongEdges L R ⊆ L ×ˢ R := filter_subset _ _
    have h := (card_le_card hsub).trans_eq (card_product L R)
    change (strongEdges L R).card ≤ L.card*R.card at h
    rw [strong_card] at h
    exact h
  have hd : H.card*(e+t) ≤ max L.card R.card*d := by
    have h := summed_strong_count L R H
    rw [strong_card] at h
    exact h
  have hz := cross_pairs_count C L hLC hsmall hlarge
  change L.card*R.card ≤ (badPairs C L).card + e at hz
  change d + (badPairs C L).card ≤ s at hcapacity
  have hs : d + L.card*R.card ≤ s+e := by omega
  exact boundary_arithmetic L.card R.card H.card e t d s he hd hs

set_option maxRecDepth 4096 in
/-- Boundary-pair strengthening under the abstract high-site coverage condition. -/
theorem coverage_boundary_bound (C H : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b)) :
    let L := C.filter (· ≤ 135)
    let R := C \ L
    let M := max L.card R.card
    let slack := (C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2) -
      ((272-H.card) + Nat.choose (L.card+1) 2)
    M*slack ≥ M*min L.card R.card*min H.card M + (boundaryPairs L R).card*max M H.card := by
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
  exact boundary_from_deficit C L H slack hLC hsmall hlarge hcapacity

end ClassicalSchur.TerminalBoundaryOverlap546

namespace ClassicalSchur.TerminalBoundaryOverlap546
open Finset TerminalInsert546

set_option maxRecDepth 4096 in
/-- Boundary-pair inequality for an arbitrary maximal sum-free subset of
    `[1,546]` containing 546. -/
theorem set_boundary_bound (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B)) :
    let C := B.filter (· ≤ 272)
    let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
    let L := C.filter (· ≤ 135)
    let R := C \ L
    let M := max L.card R.card
    let slack := (C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2) -
      ((272-H.card) + Nat.choose (L.card+1) 2)
    M*slack ≥ M*min L.card R.card*min H.card M + (boundaryPairs L R).card*max M H.card := by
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
  exact coverage_boundary_bound C H hc hh hcover

end ClassicalSchur.TerminalBoundaryOverlap546
