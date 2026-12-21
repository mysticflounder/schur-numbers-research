/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalGeometricCoverage546
import ClassicalSchur.TerminalGeometricSaturated546
import ClassicalSchur.TerminalGeometricProfiles546

/-! Joint actual-fiber deficits for high-site blocker pairs. -/
namespace ClassicalSchur.TerminalJointGeometric546
open Finset TerminalGeometric546
  TerminalHighLow546 TerminalLowPairDeficit546 TerminalGeometricCoverage546

/-- If the two low sites sum to at least 272, their productive fibers are disjoint. -/
theorem fibers_disjoint (H : Finset ℕ) {c d : ℕ} (hcd : 272 ≤ c+d) :
    Disjoint (doubleFiber H c) (singleFiber H d) := by
  apply disjoint_left.mpr
  intro a ha hb
  have ha' := mem_Icc.mp (mem_inter.mp ha).2
  rcases mem_union.mp (mem_inter.mp hb).2 with hb | hb
  · have hb' := mem_Icc.mp hb
    omega
  · have hb' := mem_Icc.mp hb
    omega

/-- The loss of actual fibers at such a pair of sites is at least the number
    of high sites. -/
theorem joint_fiber_deficit (H : Finset ℕ) {c d : ℕ} (hcd : 272 ≤ c+d) :
    H.card ≤ (H.card - (doubleFiber H c).card) +
      (H.card - (singleFiber H d).card) := by
  have hd : Disjoint (doubleFiber H c) (singleFiber H d) := fibers_disjoint H hcd
  have hu : doubleFiber H c ∪ singleFiber H d ⊆ H := by
    intro a ha
    rcases mem_union.mp ha with ha | ha <;> exact (mem_inter.mp ha).1
  have hc := card_le_card hu
  rw [card_union_of_disjoint hd] at hc
  omega

/-- Sum of actual fiber sizes and their deficits equals the full indexed capacity. -/
theorem fiber_sum_budget (H I : Finset ℕ) (F : ℕ → Finset ℕ)
    (hF : ∀ x ∈ I, F x ⊆ H) :
    (∑ x ∈ I, (F x).card) + (∑ x ∈ I, (H.card - (F x).card)) = I.card * H.card := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _x ∈ I, H.card := by
      apply sum_congr rfl
      intro x hx
      have hh := card_le_card (hF x hx)
      omega
    _ = _ := by simp

/-- Joint loss for a single cross pair lowers the combined indexed-pair capacity. -/
theorem pair_capacity_joint (H C : Finset ℕ) {c d : ℕ}
    (hc : c ∈ C.filter (· ≤ 135))
    (hd : d ∈ C.filter (fun x => 136 ≤ x ∧ x ≤ 272)) (hcd : 272 ≤ c+d) :
    let L := C.filter (· ≤ 135)
    let U := C.filter (fun x => 136 ≤ x ∧ x ≤ 272)
    (doublePairs H C).card + (singlePairs H C).card + H.card ≤
      L.card*H.card + U.card*H.card := by
  let L := C.filter (· ≤ 135)
  let U := C.filter (fun x => 136 ≤ x ∧ x ≤ 272)
  have hdouble : (doublePairs H C).card ≤ ∑ x ∈ L, (doubleFiber H x).card := by
    refine card_biUnion_le.trans ?_
    apply sum_le_sum
    intro x hx
    exact card_image_le
  have hsingle : (singlePairs H C).card ≤ ∑ x ∈ U, (singleFiber H x).card := by
    refine card_biUnion_le.trans ?_
    apply sum_le_sum
    intro x hx
    exact card_image_le
  have hdb := fiber_sum_budget H L (doubleFiber H) (fun _ _ => inter_subset_left)
  have hsb := fiber_sum_budget H U (singleFiber H) (fun _ _ => inter_subset_left)
  have hdle : H.card - (doubleFiber H c).card ≤
      ∑ x ∈ L, (H.card - (doubleFiber H x).card) :=
    single_le_sum (f := fun x => H.card - (doubleFiber H x).card) (fun _ _ => Nat.zero_le _) hc
  have hsle : H.card - (singleFiber H d).card ≤
      ∑ x ∈ U, (H.card - (singleFiber H x).card) :=
    single_le_sum (f := fun x => H.card - (singleFiber H x).card) (fun _ _ => Nat.zero_le _) hd
  have hj := joint_fiber_deficit H hcd
  change (doublePairs H C).card + (singlePairs H C).card + H.card ≤
    L.card*H.card + U.card*H.card
  omega

set_option maxRecDepth 4096 in
/-- One joint-deficit cross pair tightens the covered high-site budget by |H|. -/
theorem coverage_joint (C H : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b))
    {c d : ℕ} (hcL : c ∈ C.filter (· ≤ 135))
    (hdU : d ∈ C.filter (fun x => 136 ≤ x ∧ x ≤ 272)) (hcd : 272 ≤ c+d) :
    let L := C.filter (· ≤ 135)
    (272-H.card) + (badPairs C L).card + H.card + Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 := by
  let L := C.filter (· ≤ 135)
  let U := C.filter (fun x => 136 ≤ x ∧ x ≤ 272)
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
  have hpairs := pair_capacity_joint H C hcL hdU hcd
  change (doublePairs H C).card + (singlePairs H C).card + H.card ≤
    L.card*H.card + U.card*H.card at hpairs
  change (272-H.card) ≤ (refinedCover C H L).card at hcovercard
  dsimp only [refinedCover] at hcovercard
  change (272-H.card) + (badPairs C L).card + H.card + Nat.choose (L.card+1) 2 ≤
    C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2
  have hmul := congrArg (fun n : ℕ => H.card*n) hpart
  nlinarith

end ClassicalSchur.TerminalJointGeometric546
namespace ClassicalSchur.TerminalLowPairDeficit546
open Finset TerminalHighLow546 TerminalOneHigh546

theorem cross_pair_joint (C L : Finset ℕ) (hLC : L ⊆ C)
    (hsmall : ∀ x ∈ L, x ≤ 135)
    (hlarge : ∀ y ∈ C \ L, 136 ≤ y)
    (hsum : ∀ x ∈ L, ∀ y ∈ C \ L, x + y ≤ 273) :
    L.card * (C \ L).card ≤ (badPairs C L).card := by
  classical
  have hinj : (L.product (C \ L)).card ≤ (badPairs C L).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => s(p.1,p.2))
    · intro p hp
      obtain ⟨hpL,hpR⟩ := mem_product.mp hp
      have hpC := (mem_sdiff.mp hpR).1
      have hpnot := (mem_sdiff.mp hpR).2
      apply mem_filter.mpr
      constructor
      · exact mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨hLC hpL,hpC⟩,
          fun h => hpnot (mk_mem_sym2_iff.mp h).2⟩
      · simpa [ssum] using hsum p.1 hpL p.2 hpR
    · intro p hp q hq he
      have hpL : p.1 ∈ L := (mem_product.mp hp).1
      have hqR : q.2 ∈ C \ L := (mem_product.mp hq).2
      rcases Sym2.eq_iff.mp he with h | h
      · cases p; cases q; simp_all
      · have := hsmall p.1 hpL
        have := hlarge q.2 hqR
        omega
  simpa using hinj

end ClassicalSchur.TerminalLowPairDeficit546

namespace ClassicalSchur.TerminalJointGeometric546
open Finset TerminalHighLow546 TerminalLowPairDeficit546 TerminalGeometricCoverage546

set_option maxRecDepth 4096 in
/-- If neither a full high-site loss nor all cross-pair losses fit in the
    budget, the assumed high-site coverage is impossible. -/
theorem joint_profile_exclusion (C H : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b))
    (hhi : let L := C.filter (· ≤ 135)
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 <
        (272-H.card) + Nat.choose (L.card+1) 2 + H.card)
    (hcross : let L := C.filter (· ≤ 135)
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 <
        (272-H.card) + Nat.choose (L.card+1) 2 + L.card*(C \ L).card) : False := by
  let L := C.filter (· ≤ 135)
  let U := C.filter (fun x => 136 ≤ x ∧ x ≤ 272)
  have hLC : L ⊆ C := filter_subset _ _
  by_cases hp : ∃ c ∈ L, ∃ d ∈ C \ L, 272 ≤ c+d
  · obtain ⟨c,hcL,d,hdR,hcd⟩ := hp
    have hdU : d ∈ U := by
      have hdC := (mem_sdiff.mp hdR).1
      have hdN := (mem_sdiff.mp hdR).2
      have hn : ¬ d ≤ 135 := by intro h; exact hdN (mem_filter.mpr ⟨hdC,h⟩)
      exact mem_filter.mpr ⟨hdC,by have := hc d hdC; omega⟩
    have hb := coverage_joint C H hc hh hcover hcL hdU hcd
    change (272-H.card) + (badPairs C L).card + H.card + Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 at hb
    change C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 <
      (272-H.card) + Nat.choose (L.card+1) 2 + H.card at hhi
    omega
  · have hsmall : ∀ x ∈ L, x ≤ 135 := fun _ hx => (mem_filter.mp hx).2
    have hlarge : ∀ x ∈ C \ L, 136 ≤ x := by
      intro x hx
      have hxC := (mem_sdiff.mp hx).1
      have hxN := (mem_sdiff.mp hx).2
      have hn : ¬ x ≤ 135 := by intro h; exact hxN (mem_filter.mpr ⟨hxC,h⟩)
      omega
    have hsum : ∀ x ∈ L, ∀ y ∈ C \ L, x+y ≤ 273 := by
      intro x hx y hy
      have hn : ¬ 272 ≤ x+y := by intro h; exact hp ⟨x,hx,y,hy,h⟩
      omega
    have hz := cross_pair_joint C L hLC hsmall hlarge hsum
    have hb := TerminalGeometricCoverage546.coverage_bound C H hc hh hcover
    dsimp only at hb
    change C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 <
      (272-H.card) + Nat.choose (L.card+1) 2 + L.card*(C \ L).card at hcross
    change (272-H.card) + (badPairs C L).card +
      (∑ c ∈ L, (H.card - (272-2*c))) +
      (∑ c ∈ U, (H.card - 2*(272-c))) + Nat.choose (L.card+1) 2 ≤
        C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 at hb
    omega

end ClassicalSchur.TerminalJointGeometric546
namespace ClassicalSchur.TerminalJointGeometric546
open Finset TerminalInsert546

set_option maxRecDepth 4096 in
/-- The joint profile exclusion for arbitrary maximal sum-free subsets of
    `[1,546]` containing 546. -/
theorem set_profile_exclusion (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hhi : let C := B.filter (· ≤ 272)
      let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
      let L := C.filter (· ≤ 135)
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 <
        (272-H.card) + Nat.choose (L.card+1) 2 + H.card)
    (hcross : let C := B.filter (· ≤ 272)
      let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
      let L := C.filter (· ≤ 135)
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 <
        (272-H.card) + Nat.choose (L.card+1) 2 + L.card*(C \ L).card) : False := by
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
  exact joint_profile_exclusion C H hc hh hcover hhi hcross

end ClassicalSchur.TerminalJointGeometric546

namespace ClassicalSchur.TerminalJointGeometric546
open Finset TerminalInsert546 TerminalGeometricProfiles546

/-- Fourteen profiles ruled out by the joint deficit criterion. -/
def excludedProfile (k h l : ℕ) : Prop :=
  (k=25 ∧ h=4 ∧ l=13) ∨ (k=25 ∧ h=5 ∧ l=14) ∨
  (k=25 ∧ h=6 ∧ l=15) ∨ (k=25 ∧ h=7 ∧ l=16) ∨
  (k=25 ∧ h=10 ∧ l=1) ∨ (k=25 ∧ h=11 ∧ l=2) ∨
  (k=25 ∧ h=12 ∧ l=3) ∨ (k=25 ∧ h=13 ∧ l=4) ∨
  (k=25 ∧ h=13 ∧ l=5) ∨ (k=26 ∧ h=12 ∧ l=1) ∨
  (k=26 ∧ h=13 ∧ l=2) ∨ (k=26 ∧ h=14 ∧ l=3) ∨
  (k=26 ∧ h=15 ∧ l=4) ∨ (k=26 ∧ h=16 ∧ l=5)

/-- The fourteen profiles satisfy both strict joint-deficit budget tests. -/
theorem excludedProfile_arithmetic {k h l : ℕ} (hp : excludedProfile k h l) :
    let m := k-1-h
    m + h*(m+l) + Nat.choose (m+1) 2 < (272-h) + Nat.choose (l+1) 2 + h ∧
    m + h*(m+l) + Nat.choose (m+1) 2 < (272-h) + Nat.choose (l+1) 2 + l*(m-l) := by
  rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num [Nat.choose]

/-- None of the listed profiles is realized by an arbitrary maximal sum-free
    subset of `[1,546]` containing 546. -/
theorem exclude_fourteen_profiles (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B)) :
    ¬ excludedProfile B.card (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card
      ((B.filter (· ≤ 272)).filter (· ≤ 135)).card := by
  intro hp
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  let L := C.filter (· ≤ 135)
  have hpart := set_card_partition B hB ht hs
  change B.card = 1 + C.card + H.card at hpart
  have hm : C.card = B.card - 1 - H.card := by omega
  have hLC : L ⊆ C := filter_subset _ _
  have ha := excludedProfile_arithmetic hp
  change (B.card-1-H.card) + H.card*((B.card-1-H.card)+L.card) +
      Nat.choose ((B.card-1-H.card)+1) 2 <
        (272-H.card)+Nat.choose (L.card+1) 2+H.card ∧
    (B.card-1-H.card) + H.card*((B.card-1-H.card)+L.card) +
      Nat.choose ((B.card-1-H.card)+1) 2 <
        (272-H.card)+Nat.choose (L.card+1) 2+L.card*((B.card-1-H.card)-L.card) at ha
  rw [← hm] at ha
  apply set_profile_exclusion B hB ht hs hmax
  · exact ha.1
  · dsimp only
    rw [card_sdiff_of_subset hLC]
    exact ha.2

end ClassicalSchur.TerminalJointGeometric546
