/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalActualDeficitCoverage546
import ClassicalSchur.TerminalGeometricProfiles546

namespace ClassicalSchur.TerminalNearcriticalH8546

open Finset
namespace P9Accounting

/-- Arithmetic of the h=8, l=12, r=4 coverage budget. -/
theorem profile_accounting (H : Finset ℕ) (d : ℕ → ℕ) (e : ℕ)
    (hH : H.card = 8) (hemax : e ≤ 48)
    (hcover : ∀ b ∈ H, e ≤ 12*d b)
    (hbudget : (∑ b ∈ H, d b) + 48 ≤ 34 + e) :
    46 ≤ e ∧ ∀ b ∈ H, d b ≤ 6 := by
  have hsum : 8*e ≤ 12*(∑ b ∈ H, d b) := by
    calc
      8*e = ∑ _b ∈ H, e := by simp [hH]
      _ ≤ ∑ b ∈ H, 12*d b := sum_le_sum hcover
      _ = 12*(∑ b ∈ H, d b) := by rw [mul_sum]
  have he42 : 42 ≤ e := by omega
  have heach : ∀ b ∈ H, 4 ≤ d b := by
    intro b hb
    have hi := hcover b hb
    omega
  have htotal : 32 ≤ ∑ b ∈ H, d b := by
    have := sum_le_sum (fun b hb => heach b hb)
    simpa [hH] using this
  constructor
  · omega
  · intro b hb
    have herase : 28 ≤ ∑ c ∈ H.erase b, d c := by
      have h := sum_le_sum (s := H.erase b) (fun c hc => heach c (mem_of_mem_erase hc))
      simpa [card_erase_of_mem hb, hH] using h
    have hs := sum_erase_add H d hb
    omega

open ClassicalSchur.TerminalOverlapEdgeCover

/-- With at least 46 edges, every large vertex has at least ten small
    neighbours. -/
theorem neighbor_count (L R : Finset ℕ) (d : ℕ)
    (hL : L.card = 12) (hR : R.card = 4) (hd : d ∈ R)
    (he : 46 ≤ (conflictEdges L R).card) :
    10 ≤ (L.filter (fun c => 274 ≤ c+d)).card := by
  let N := L.filter (fun c => 274 ≤ c+d)
  have hsub : conflictEdges L R ⊆
      (L ×ˢ R.erase d) ∪ (N.image fun c => (c,d)) := by
    intro p hp
    have hp' := mem_filter.mp hp
    have ⟨hpL,hpR⟩ := mem_product.mp hp'.1
    by_cases heq : p.2 = d
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨p.1,mem_filter.mpr ⟨hpL,?_⟩,?_⟩
      · simpa [heq] using hp'.2
      · exact Prod.ext rfl heq.symm
    · apply mem_union_left
      exact mem_product.mpr ⟨hpL,mem_erase.mpr ⟨heq,hpR⟩⟩
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have himage : (N.image fun c => (c,d)).card ≤ N.card := card_image_le
  rw [card_product,card_erase_of_mem hd,hL,hR] at hcard
  change 10 ≤ N.card
  omega

/-- At a site with at most six deficient endpoints, every large vertex is
    deficient if the conflict graph has at least 46 edges. -/
theorem all_large_deficient (L R : Finset ℕ) (b : ℕ)
    (hL : L.card = 12) (hR : R.card = 4)
    (he : 46 ≤ (conflictEdges L R).card)
    (hbd : (deficientSmall L b).card + (deficientLarge R b).card ≤ 6) :
    ∀ d ∈ R, d ∈ deficientLarge R b := by
  intro d hd
  by_contra hnot
  have hn := neighbor_count L R d hL hR hd he
  have hsub : L.filter (fun c => 274 ≤ c+d) ⊆ deficientSmall L b := by
    intro c hc
    have hc' := mem_filter.mp hc
    apply mem_filter.mpr
    refine ⟨hc'.1,?_⟩
    intro hgood
    have hddef : d ∈ deficientLarge R b := by
      apply mem_filter.mpr
      refine ⟨hd,?_⟩
      omega
    exact hnot hddef
  have hs := card_le_card hsub
  omega

open ClassicalSchur.TerminalActualDeficitCoverage546
  ClassicalSchur.TerminalLowPairDeficit546

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The h=8, l=12 cross-edge restriction under the exact high-cover premise. -/
theorem profile_cover (C H : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b))
    (hC : C.card = 16) (hH : H.card = 8)
    (hL : (C.filter (· ≤ 135)).card = 12) :
    let L := C.filter (· ≤ 135)
    let R := C \ L
    46 ≤ (conflictEdges L R).card ∧
      ∀ b ∈ H, ∀ d ∈ R, d ∈ deficientLarge R b := by
  let L := C.filter (· ≤ 135)
  let R := C \ L
  let e := (conflictEdges L R).card
  let d := fun b => (deficientSmall L b).card + (deficientLarge R b).card
  have hLC : L ⊆ C := filter_subset _ _
  have hL' : L.card = 12 := hL
  have hR : R.card = 4 := by
    have hc := card_sdiff_add_card_eq_card hLC
    change R.card + L.card = C.card at hc
    omega
  have hemax : e ≤ 48 := by
    have he := (card_le_card (filter_subset (fun p : ℕ × ℕ => 274 ≤ p.1+p.2) (L ×ˢ R))).trans_eq (card_product L R)
    change e ≤ L.card * R.card at he
    rw [hL',hR] at he
    omega
  have hsmall : ∀ c ∈ L, c ≤ 135 := fun _ hx => (mem_filter.mp hx).2
  have hlarge : ∀ c ∈ R, 136 ≤ c := by
    intro c hc
    have hcC := (mem_sdiff.mp hc).1
    have hcL := (mem_sdiff.mp hc).2
    have hn : ¬ c ≤ 135 := by intro h; exact hcL (mem_filter.mpr ⟨hcC,h⟩)
    omega
  have hcross := cross_pairs_count C L hLC hsmall hlarge
  change L.card * R.card ≤ (badPairs C L).card + e at hcross
  rw [hL',hR] at hcross
  have hb := coverage_actual_deficit C H hc hh hcover
  change (272-H.card) + (badPairs C L).card + (∑ b ∈ H, d b) +
      Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 at hb
  rw [hC,hH,hL'] at hb
  norm_num [Nat.choose] at hb
  have hbudget : (∑ b ∈ H, d b) + 48 ≤ 34 + e := by omega
  have hsite : ∀ b ∈ H, e ≤ 12*d b := by
    intro b hb
    have hh := site_edge_count L R b
    change e ≤ max L.card R.card * d b at hh
    simpa [hL',hR] using hh
  have ha := profile_accounting H d e hH hemax hsite hbudget
  constructor
  · exact ha.1
  · intro b hb r hr
    exact all_large_deficient L R b hL' hR ha.1 (ha.2 b hb) r hr

open ClassicalSchur.TerminalInsert546 ClassicalSchur.TerminalGeometricProfiles546

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The cross-edge restriction for an arbitrary maximal terminal set with
    25 sites, eight high sites and twelve small-low sites. -/
theorem maximal_profile (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hk : B.card = 25)
    (hH : (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card = 8)
    (hL : ((B.filter (· ≤ 272)).filter (· ≤ 135)).card = 12) :
    let C := B.filter (· ≤ 272)
    let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
    let L := C.filter (· ≤ 135)
    let R := C \ L
    46 ≤ (conflictEdges L R).card ∧
      ∀ b ∈ H, ∀ d ∈ R, d ∈ deficientLarge R b := by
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
  have hC : C.card = 16 := by
    have hp := set_card_partition B hB ht hs
    change B.card = 1 + C.card + H.card at hp
    change H.card = 8 at hH
    omega
  exact profile_cover C H hc hh hcover hC hH hL

end P9Accounting

end ClassicalSchur.TerminalNearcriticalH8546
