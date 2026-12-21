/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalLowPairBounds546

/-! Finite bipartite edge-cover bound for the geometric overlap argument. -/
namespace ClassicalSchur.TerminalOverlapEdgeCover
open Finset

/-- A vertex cover bounds the number of edges by the larger side size
    times the number of selected vertices. -/
theorem edge_cover_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L A : Finset α) (R B : Finset β) (E : Finset (α × β))
    (hE : E ⊆ L ×ˢ R)
    (hcover : ∀ p ∈ E, p.1 ∈ A ∨ p.2 ∈ B) :
    E.card ≤ max L.card R.card * (A.card + B.card) := by
  classical
  have hsub : E ⊆ (A ×ˢ R) ∪ (L ×ˢ B) := by
    intro p hp
    have hpLR := mem_product.mp (hE hp)
    rcases hcover p hp with ha | hb
    · exact mem_union_left _ (mem_product.mpr ⟨ha,hpLR.2⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨hpLR.1,hb⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  simp only [card_product] at hc
  have hl : L.card ≤ max L.card R.card := le_max_left _ _
  have hr : R.card ≤ max L.card R.card := le_max_right _ _
  nlinarith

/-- Small/large pairs whose sum itself is a possible high blocker. -/
def conflictEdges (L R : Finset ℕ) : Finset (ℕ × ℕ) :=
  (L ×ˢ R).filter (fun p => 274 ≤ p.1 + p.2)

/-- Small sites that fail to deliver both high contributions at b. -/
def deficientSmall (L : Finset ℕ) (b : ℕ) : Finset ℕ :=
  L.filter (fun c => ¬ (274+c ≤ b ∧ b+c ≤ 545))

/-- Large-low sites that deliver neither high contribution at b. -/
def deficientLarge (R : Finset ℕ) (b : ℕ) : Finset ℕ :=
  R.filter (fun d => ¬ (b+d ≤ 545 ∨ 274+d ≤ b))

/-- An indexed good pair or a per-high-site deficient entry occupies each slot. -/
theorem indexed_capacity (H C : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    ((H ×ˢ C).filter (fun p => P p.1 p.2)).card +
      (∑ b ∈ H, (C.filter (fun c => ¬ P b c)).card) = H.card*C.card := by
  have hs := card_filter_add_card_filter_not (s := H ×ˢ C) (fun p => P p.1 p.2)
  have hc : ((H ×ˢ C).filter (fun p => ¬ P p.1 p.2)).card =
      ∑ b ∈ H, (C.filter (fun c => ¬ P b c)).card := by
    simp only [card_filter, sum_product]
  rw [hc, card_product] at hs
  exact hs

/-- At each b, deficient sites form a cover of all conflict edges. -/
theorem site_edge_count (L R : Finset ℕ) (b : ℕ) :
    (conflictEdges L R).card ≤ max L.card R.card *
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
      exact mem_filter.mpr ⟨hpLR.1, hc⟩

/-- Summing the edge covers over the high sites. -/
theorem summed_edge_count (L R H : Finset ℕ) :
    H.card * (conflictEdges L R).card ≤ max L.card R.card *
      (∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)) := by
  calc
    H.card * (conflictEdges L R).card = ∑ _b ∈ H, (conflictEdges L R).card := by simp
    _ ≤ ∑ b ∈ H, max L.card R.card *
          ((deficientSmall L b).card + (deficientLarge R b).card) := by
            exact sum_le_sum (fun b _ => site_edge_count L R b)
    _ = _ := by rw [mul_sum]

/-- Cross pairs are either conflict edges or distinct bad low pairs. -/
theorem cross_pairs_count (C L : Finset ℕ) (hLC : L ⊆ C)
    (hsmall : ∀ c ∈ L, c ≤ 135) (hlarge : ∀ d ∈ C \ L, 136 ≤ d) :
    L.card * (C \ L).card ≤
      (ClassicalSchur.TerminalLowPairDeficit546.badPairs C L).card +
        (conflictEdges L (C \ L)).card := by
  classical
  let R := C \ L
  let P := L ×ˢ R
  let N := P.filter (fun p => ¬ (274 ≤ p.1+p.2))
  have hn : N.card ≤ (ClassicalSchur.TerminalLowPairDeficit546.badPairs C L).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => s(p.1,p.2))
    · intro p hp
      obtain ⟨hpLR,hpsum⟩ := mem_filter.mp hp
      have ⟨hpL,hpR⟩ := mem_product.mp hpLR
      have hpC := (mem_sdiff.mp hpR).1
      have hpnot := (mem_sdiff.mp hpR).2
      apply mem_filter.mpr
      constructor
      · exact mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨hLC hpL,hpC⟩,
          fun h => hpnot (mk_mem_sym2_iff.mp h).2⟩
      · simp [ClassicalSchur.TerminalOneHigh546.ssum]
        omega
    · intro p hp q hq he
      have hpL := (mem_product.mp (mem_filter.mp hp).1).1
      have hqR := (mem_product.mp (mem_filter.mp hq).1).2
      rcases Sym2.eq_iff.mp he with h | h
      · exact Prod.ext h.1 h.2
      · have := hsmall p.1 hpL
        have := hlarge q.2 hqR
        omega
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p => 274 ≤ p.1+p.2)
  change (conflictEdges L R).card + N.card = P.card at hsplit
  rw [show P.card = L.card * R.card from card_product _ _] at hsplit
  change L.card * R.card ≤
    (ClassicalSchur.TerminalLowPairDeficit546.badPairs C L).card + (conflictEdges L R).card
  omega

/-- Algebraic aggregation of the overlap and missing low-pair capacities. -/
theorem overlap_arithmetic (l r h e d s : ℕ)
    (he : e ≤ l*r)
    (hd : h*e ≤ max l r*d)
    (hs : d + l*r ≤ s + e) :
    min l r * min h (max l r) ≤ s := by
  by_cases hl : l ≤ r
  · simp only [max_eq_right hl, min_eq_left hl] at *
    by_cases hh : h ≤ r
    · simp only [min_eq_left hh]
      by_cases hr : r = 0
      · subst r
        simp_all
      · have hrpos : 0 < r := by omega
        have hs' := Nat.mul_le_mul_left r hs
        have he' := Nat.mul_le_mul_left (r-h) he
        nlinarith
    · have hh' : r ≤ h := by omega
      simp only [min_eq_right hh']
      have he' := Nat.mul_le_mul_left (h-r) he
      nlinarith
  · have hl' : r ≤ l := by omega
    simp only [max_eq_left hl', min_eq_right hl'] at *
    by_cases hh : h ≤ l
    · simp only [min_eq_left hh]
      have hs' := Nat.mul_le_mul_left l hs
      have he' := Nat.mul_le_mul_left (l-h) he
      nlinarith
    · have hh' : l ≤ h := by omega
      simp only [min_eq_right hh']
      have he' := Nat.mul_le_mul_left (h-l) he
      nlinarith

/-- The graph and low-pair counts yield the overlap bound whenever a
    coverage calculation bounds their combined deficit by s. -/
theorem overlap_from_deficit (C L H : Finset ℕ) (s : ℕ) (hLC : L ⊆ C)
    (hsmall : ∀ c ∈ L, c ≤ 135) (hlarge : ∀ d ∈ C \ L, 136 ≤ d)
    (hcapacity :
      (∑ b ∈ H, ((deficientSmall L b).card +
        (deficientLarge (C \ L) b).card)) +
      (ClassicalSchur.TerminalLowPairDeficit546.badPairs C L).card ≤ s) :
    min L.card (C \ L).card * min H.card (max L.card (C \ L).card) ≤ s := by
  let R := C \ L
  let e := (conflictEdges L R).card
  let d := ∑ b ∈ H, ((deficientSmall L b).card + (deficientLarge R b).card)
  have he : e ≤ L.card * R.card := by
    exact (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
  have hd : H.card * e ≤ max L.card R.card * d := summed_edge_count L R H
  have hz := cross_pairs_count C L hLC hsmall hlarge
  change L.card * R.card ≤
    (ClassicalSchur.TerminalLowPairDeficit546.badPairs C L).card + e at hz
  change d + (ClassicalSchur.TerminalLowPairDeficit546.badPairs C L).card ≤ s at hcapacity
  have hs : d + L.card * R.card ≤ s + e := by omega
  exact overlap_arithmetic L.card R.card H.card e d s he hd hs

end ClassicalSchur.TerminalOverlapEdgeCover
