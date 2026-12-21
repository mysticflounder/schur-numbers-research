/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalOneHigh546

/-! High/low coverage bound for saturated terminal classes. -/

namespace ClassicalSchur.TerminalHighLow546

open Finset MixedPairCore TerminalSaturation546 TerminalClosure546 TerminalOneHigh546

noncomputable def lowSums (C L : Finset ℕ) : Finset ℕ :=
  (C.sym2 \ L.sym2).image ssum

noncomputable def highLow (H C : Finset ℕ) : Finset ℕ :=
  (H ×ˢ C).image fun p => if p.1 + p.2 ≤ 545 then p.1 + p.2 else p.1 - p.2

noncomputable def highLowExtra (H L : Finset ℕ) : Finset ℕ :=
  (H ×ˢ L).image fun p => p.1 - p.2

theorem lowSums_card (C L : Finset ℕ) (hLC : L ⊆ C) :
    (lowSums C L).card + Nat.choose (L.card + 1) 2 ≤ Nat.choose (C.card + 1) 2 := by
  have h := card_image_le (s := C.sym2 \ L.sym2) (f := ssum)
  have hs := card_sdiff_of_subset (sym2_mono hLC)
  have hm := card_le_card (sym2_mono hLC)
  rw [card_sym2, card_sym2] at hs
  rw [card_sym2, card_sym2] at hm
  change (lowSums C L).card ≤ _ at h
  omega

theorem low_sum_mem (C L : Finset ℕ) {a b : ℕ} (ha : a ∈ C) (hb : b ∈ C)
    (hL : ∀ x ∈ L, x ≤ 135) (hab : 274 ≤ a+b) : a+b ∈ lowSums C L := by
  apply mem_image.mpr
  refine ⟨s(a,b), mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha,hb⟩, ?_⟩, by simp [ssum]⟩
  intro he
  have hh := mk_mem_sym2_iff.mp he
  have h1 := hL a hh.1
  have h2 := hL b hh.2
  omega

theorem high_sum_mem (H C : Finset ℕ) {a b : ℕ} (ha : a ∈ H) (hb : b ∈ C)
    (hs : a+b ≤ 545) : a+b ∈ highLow H C := by
  apply mem_image.mpr
  exact ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, by simp [hs]⟩

theorem high_diff_mem (H C L : Finset ℕ) {a b : ℕ} (ha : a ∈ H) (hb : b ∈ C)
    (hbL : b ≤ 135 → b ∈ L) (hd : 274 ≤ a-b) :
    a-b ∈ highLow H C ∪ highLowExtra H L := by
  by_cases hs : a+b ≤ 545
  · have hb' : b ≤ 135 := by omega
    apply mem_union_right
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hbL hb'⟩,rfl⟩
  · apply mem_union_left
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by simp [hs]⟩

noncomputable def covering (C H L : Finset ℕ) : Finset ℕ :=
  ((lowSums C L ∪ C.image (546 - ·)) ∪ highLow H C) ∪ highLowExtra H L

theorem sum_block (C H L : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hl : ∀ x ∈ L, x ≤ 135) {a b z : ℕ} (hz : 274 ≤ z ∧ z ≤ 545)
    (ha : a ∈ insert 546 (C ∪ H)) (hb : b ∈ insert 546 (C ∪ H))
    (he : a+b=z) : z ∈ covering C H L := by
  simp only [mem_insert, mem_union] at ha hb
  rcases ha with rfl | ha | ha <;> rcases hb with rfl | hb | hb
  all_goals try (have := hc _ (by assumption); omega)
  all_goals try (have := hh _ (by assumption); omega)
  all_goals try omega
  · apply mem_union_left _
    apply mem_union_left _
    apply mem_union_left _
    exact he ▸ low_sum_mem C L ha hb hl (by omega)
  · apply mem_union_left _
    apply mem_union_right _
    have h := high_sum_mem H C hb ha (by omega : b+a ≤ 545)
    simpa [he, add_comm] using h
  · apply mem_union_left _
    apply mem_union_right _
    have h := high_sum_mem H C ha hb (by omega : a+b ≤ 545)
    simpa [he] using h
  · have h1 := hh a ha
    have h2 := hh b hb
    omega

theorem diff_block (C H L : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hL : ∀ x ∈ C, x ≤ 135 → x ∈ L) {a b z : ℕ}
    (hz : 274 ≤ z ∧ z ≤ 545) (ha : a ∈ insert 546 (C ∪ H))
    (hb : b ∈ insert 546 (C ∪ H)) (he : a+z=b) : z ∈ covering C H L := by
  simp only [mem_insert, mem_union] at ha hb
  rcases ha with rfl | ha | ha <;> rcases hb with rfl | hb | hb
  all_goals try (have := hc _ (by assumption); omega)
  all_goals try (have := hh _ (by assumption); omega)
  all_goals try omega
  · apply mem_union_left _
    apply mem_union_left _
    apply mem_union_right _
    exact mem_image.mpr ⟨a, ha, by omega⟩
  · have hd : 274 ≤ b-a := by omega
    have h := high_diff_mem H C L hb ha (hL a ha) hd
    have hz' : z = b-a := by omega
    rw [hz']
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  · have h1 := hh a ha
    have h2 := hh b hb
    omega

set_option maxRecDepth 4096 in
theorem coverage_bound (C H : Finset ℕ)
    (hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272) (hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b)) :
    let L := C.filter (· ≤ 135)
    (272 - H.card) + Nat.choose (L.card + 1) 2 ≤
      C.card + H.card*C.card + H.card*L.card + Nat.choose (C.card + 1) 2 := by
  let L := C.filter (· ≤ 135)
  have hL : L ⊆ C := filter_subset _ _
  have ht : Icc 274 545 \ H ⊆ covering C H L := by
    intro z hz
    have hz' := mem_Icc.mp (mem_sdiff.mp hz).1
    rcases hcover z hz with ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
    · exact sum_block C H L hc hh (fun _ h => (mem_filter.mp h).2) hz' ha hb he
    · exact diff_block C H L hc hh (fun _ hx hl => mem_filter.mpr ⟨hx,hl⟩) hz' ha hb he
  have hhsub : H ⊆ Icc 274 545 := fun x hx => mem_Icc.mpr (hh x hx)
  have hhcard : H.card ≤ 272 := by
    have hh' := card_le_card hhsub
    have : (Icc 274 545).card = 272 := by decide
    omega
  have htarget : (Icc 274 545 \ H).card = 272 - H.card := by
    rw [card_sdiff_of_subset hhsub]
    congr 1
  have htcard := card_le_card ht
  rw [htarget] at htcard
  have h1 := card_union_le ((lowSums C L ∪ C.image (546 - ·)) ∪ highLow H C) (highLowExtra H L)
  have h2 := card_union_le (lowSums C L ∪ C.image (546 - ·)) (highLow H C)
  have h3 := card_union_le (lowSums C L) (C.image (546 - ·))
  have hi : (C.image (546 - ·)).card ≤ C.card := card_image_le
  have hj : (highLow H C).card ≤ H.card*C.card := by
    exact (card_image_le.trans_eq (card_product H C))
  have hk : (highLowExtra H L).card ≤ H.card*L.card := by
    exact (card_image_le.trans_eq (card_product H L))
  have hs := lowSums_card C L hL
  change (272 - H.card) + Nat.choose (L.card + 1) 2 ≤
      C.card + H.card*C.card + H.card*L.card + Nat.choose (C.card + 1) 2
  change _ ≤ (covering C H L).card at htcard
  dsimp only [covering] at htcard
  omega

set_option maxRecDepth 4096 in
theorem terminal_bound {c : Word} (hp : Proper 546 c) (hs : Saturated c) :
    let C := (terminal c).filter (· ≤ 272)
    let H := (terminal c).filter (fun x => 274 ≤ x ∧ x ≤ 545)
    let L := C.filter (· ≤ 135)
    (272 - H.card) + Nat.choose (L.card + 1) 2 ≤
      C.card + H.card*C.card + H.card*L.card + Nat.choose (C.card + 1) 2 := by
  let B := terminal c
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  have hmid : 273 ∉ B := by
    intro h
    have he := (mem_sites.mp h).2.2
    exact hp 273 273 (by decide) (by decide) (by decide) ⟨rfl, by simpa using he⟩
  have htop : 546 ∈ B := mem_terminal c
  have hB : B = insert 546 (C ∪ H) := by
    ext x
    constructor
    · intro hx
      have ⟨lo,hi,_⟩ := mem_sites.mp hx
      by_cases ht : x = 546
      · exact mem_insert.mpr (Or.inl ht)
      by_cases hl : x ≤ 272
      · exact mem_insert.mpr (Or.inr (mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)))
      have hm : x ≠ 273 := by intro e; subst x; exact hmid hx
      exact mem_insert.mpr (Or.inr (mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)))
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact htop
      · rcases mem_union.mp hx with hx | hx <;> exact (mem_filter.mp hx).1
  have hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272 := by
    intro x hx
    exact ⟨(mem_sites.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545 := by
    intro x hx
    exact (mem_filter.mp hx).2
  have hcov : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b) := by
    intro z hz
    have hz' := mem_Icc.mp (mem_sdiff.mp hz).1
    rcases hs z (by omega) (by omega) with he | hblock
    · have hm : z ∈ B := mem_sites.mpr ⟨by omega,by omega,he⟩
      exact ((mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hm,hz'⟩)).elim
    · rcases hblock with ⟨a,ha,b,hbb,he⟩ | ⟨a,ha,b,hbb,he⟩ | hdouble
      · exact Or.inl ⟨a,hB ▸ ha,b,hB ▸ hbb,he⟩
      · exact Or.inr ⟨a,hB ▸ ha,b,hB ▸ hbb,he⟩
      · have := (mem_sites.mp hdouble).2.1
        omega
  exact coverage_bound C H hc hh hcov

theorem terminal_card_partition {c : Word} (hp : Proper 546 c) :
    (terminal c).card = 1 + ((terminal c).filter (· ≤ 272)).card +
      ((terminal c).filter (fun x => 274 ≤ x ∧ x ≤ 545)).card := by
  let B := terminal c
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  have hmid : 273 ∉ B := by
    intro h
    have he := (mem_sites.mp h).2.2
    exact hp 273 273 (by decide) (by decide) (by decide) ⟨rfl, by simpa using he⟩
  have htop : 546 ∈ B := mem_terminal c
  have hB : B = insert 546 (C ∪ H) := by
    ext x
    constructor
    · intro hx
      have ⟨lo,hi,_⟩ := mem_sites.mp hx
      by_cases ht : x = 546
      · exact mem_insert.mpr (Or.inl ht)
      by_cases hl : x ≤ 272
      · exact mem_insert.mpr (Or.inr (mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)))
      have hm : x ≠ 273 := by intro e; subst x; exact hmid hx
      exact mem_insert.mpr (Or.inr (mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)))
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact htop
      · rcases mem_union.mp hx with hx | hx <;> exact (mem_filter.mp hx).1
  have hdis : Disjoint C H := by
    apply disjoint_left.mpr
    intro x hc hh
    have hc' := (mem_filter.mp hc).2
    have hh' := (mem_filter.mp hh).2
    omega
  have h546 : 546 ∉ C ∪ H := by
    intro hx
    rcases mem_union.mp hx with hx | hx
    · have := (mem_filter.mp hx).2
      omega
    · have := (mem_filter.mp hx).2
      omega
  change B.card = 1 + C.card + H.card
  rw [hB, card_insert_of_notMem h546, card_union_of_disjoint hdis]
  omega

set_option maxRecDepth 4096 in
theorem no_nineteen_high_of_card_26 {c : Word} (hp : Proper 546 c) (hs : Saturated c)
    (hk : (terminal c).card = 26)
    (hh : 19 ≤ ((terminal c).filter (fun x => 274 ≤ x ∧ x ≤ 545)).card) : False := by
  let C := (terminal c).filter (· ≤ 272)
  let H := (terminal c).filter (fun x => 274 ≤ x ∧ x ≤ 545)
  let L := C.filter (· ≤ 135)
  have hpart := terminal_card_partition hp
  change (terminal c).card = 1 + C.card + H.card at hpart
  have hL : L.card ≤ C.card := card_le_card (filter_subset _ _)
  have hc : C.card ≤ 6 := by change 19 ≤ H.card at hh; omega
  have hhigh : H.card ≤ 25 := by omega
  have hb := terminal_bound hp hs
  change (272-H.card) + Nat.choose (L.card+1) 2 ≤
    C.card + H.card*C.card + H.card*L.card + Nat.choose (C.card+1) 2 at hb
  change 19 ≤ H.card at hh
  interval_cases hH : H.card <;> interval_cases hC : C.card <;>
    interval_cases hLow : L.card <;> norm_num [hH,hC,hLow, Nat.choose] at * <;> omega

set_option maxRecDepth 4096 in
theorem eighteen_high_low_le_135 {c : Word} (hp : Proper 546 c) (hs : Saturated c)
    (hk : (terminal c).card = 26)
    (hh : ((terminal c).filter (fun x => 274 ≤ x ∧ x ≤ 545)).card = 18) :
    ∀ x ∈ terminal c, x ≤ 272 → x ≤ 135 := by
  let C := (terminal c).filter (· ≤ 272)
  let H := (terminal c).filter (fun x => 274 ≤ x ∧ x ≤ 545)
  let L := C.filter (· ≤ 135)
  have hpart := terminal_card_partition hp
  change (terminal c).card = 1 + C.card + H.card at hpart
  change H.card = 18 at hh
  have hc : C.card = 7 := by omega
  have hLle : L.card ≤ C.card := card_le_card (filter_subset _ _)
  have hLle7 : L.card ≤ 7 := by omega
  have hb := terminal_bound hp hs
  change (272-H.card) + Nat.choose (L.card+1) 2 ≤
    C.card + H.card*C.card + H.card*L.card + Nat.choose (C.card+1) 2 at hb
  have hL : L.card = 7 := by
    interval_cases hLow : L.card <;>
      norm_num [hh,hc,hLow, Nat.choose] at * <;> omega
  have heq : L = C := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  intro x hx hlow
  have hxc : x ∈ C := mem_filter.mpr ⟨hx,hlow⟩
  have hxl : x ∈ L := heq ▸ hxc
  exact (mem_filter.mp hxl).2

end ClassicalSchur.TerminalHighLow546
