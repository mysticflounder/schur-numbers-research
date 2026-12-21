/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalCapacity546
import ClassicalSchur.TerminalClosure546
import Mathlib.Data.Finset.Sym

/-! Excludes a concrete one-high terminal subcase by counting unordered blockers. -/

namespace ClassicalSchur.TerminalOneHigh546

open Finset
noncomputable def ssum : Sym2 ℕ → ℕ := Sym2.lift ⟨(· + ·), Nat.add_comm⟩

noncomputable def extra (C L : Finset ℕ) : Finset (Sym2 ℕ) :=
  (C \ L).image (fun x => s(1, x))

theorem extra_card (C L : Finset ℕ) : (extra C L).card = (C \ L).card := by
  apply card_image_of_injective
  intro x y h
  have hh := (Sym2.mk_eq_mk_iff (p := (1,x)) (q := (1,y))).mp h
  rcases hh with hh | hh <;> simp_all

theorem extra_disjoint (C L : Finset ℕ) : Disjoint L.sym2 (extra C L) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
  have hxl : x ∈ L := (mk_mem_sym2_iff.mp hz).2
  exact (mem_sdiff.mp hx).2 hxl

theorem extra_subset (C L : Finset ℕ) (h1 : 1 ∈ C) : extra C L ⊆ C.sym2 := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mk_mem_sym2_iff.mpr ⟨h1,(mem_sdiff.mp hx).1⟩

theorem surviving_pair_count (C L : Finset ℕ) (hLC : L ⊆ C) (h1 : 1 ∈ C) :
    ((C.sym2 \ (L.sym2 ∪ extra C L)).image ssum).card ≤
      Nat.choose (C.card + 1) 2 -
        (Nat.choose (L.card + 1) 2 + (C.card - L.card)) := by
  calc
    _ ≤ (C.sym2 \ (L.sym2 ∪ extra C L)).card := card_image_le
    _ = _ := by
      rw [card_sdiff_of_subset (union_subset (sym2_mono hLC) (extra_subset C L h1)),
        card_union_of_disjoint (extra_disjoint C L), card_sym2, card_sym2,
        extra_card, card_sdiff_of_subset hLC]

theorem high_sum_mem (C : Finset ℕ) {a b : ℕ} (ha : a ∈ C) (hb : b ∈ C)
    (hC : ∀ x ∈ C, x ≤ 272) (hab : 274 ≤ a+b) :
    a+b ∈ ((C.sym2 \ ((C.filter (· ≤ 136)).sym2 ∪ extra C (C.filter (· ≤ 136)))).image ssum) := by
  apply mem_image.mpr
  refine ⟨s(a,b), ?_, by simp [ssum]⟩
  apply mem_sdiff.mpr
  refine ⟨mk_mem_sym2_iff.mpr ⟨ha,hb⟩, ?_⟩
  intro h
  rcases mem_union.mp h with h | h
  · have hh := mk_mem_sym2_iff.mp h
    have h1 := (mem_filter.mp hh.1).2
    have h2 := (mem_filter.mp hh.2).2
    omega
  · obtain ⟨x,hx,he⟩ := mem_image.mp h
    have he' := (Sym2.mk_eq_mk_iff (p := (1,x)) (q := (a,b))).mp he
    have hca := hC a ha
    have hcb := hC b hb
    rcases he' with he' | he' <;> simp_all <;>
      have := hC a ha <;> have := hC b hb <;> omega

noncomputable def Hs (C : Finset ℕ) : Finset ℕ :=
  (C.sym2 \ ((C.filter (· ≤ 136)).sym2 ∪ extra C (C.filter (· ≤ 136)))).image ssum

noncomputable def full (C : Finset ℕ) : Finset ℕ := insert 544 (insert 546 C)

theorem sum_case (C : Finset ℕ) (hC : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272)
    {z a b : ℕ} (hz : 274 ≤ z ∧ z ≤ 545) (ha : a ∈ full C) (hb : b ∈ full C)
    (he : a+b=z) : z ∈ Hs C ∪ C.image (546 - ·) := by
  simp only [full, mem_insert] at ha hb
  rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
  all_goals try omega
  · have hb' := hC b hb
    have b1 : b = 1 := by omega
    have z1 : z = 546-b := by omega
    rw [z1]
    exact mem_union_right _ (mem_image_of_mem _ hb)
  · have ha' := hC a ha
    have a1 : a = 1 := by omega
    have z1 : z = 546-a := by omega
    rw [z1]
    exact mem_union_right _ (mem_image_of_mem _ ha)
  · exact mem_union_left _ (by simpa [Hs, he] using high_sum_mem C ha hb (fun x hx => (hC x hx).2) (by omega))

theorem diff_case (C : Finset ℕ) (hC : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272)
    {z a b : ℕ} (hz : 274 ≤ z ∧ z ≤ 545) (ha : a ∈ full C) (hb : b ∈ full C)
    (he : a+z=b) : z ∈ C.image (546 - ·) ∪ C.image (544 - ·) := by
  simp only [full, mem_insert] at ha hb
  rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
  all_goals try omega
  all_goals try (have := hC b hb; omega)
  · have ha' := hC a ha
    have z1 : z = 544-a := by omega
    rw [z1]
    exact mem_union_right _ (mem_image_of_mem _ ha)
  · have ha' := hC a ha
    have z1 : z = 546-a := by omega
    rw [z1]
    exact mem_union_left _ (mem_image_of_mem _ ha)

set_option maxRecDepth 4096 in
theorem excluded (C : Finset ℕ) (hC : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272)
    (h1 : 1 ∈ C) (hcard : C.card = 24)
    (hlo : 11 ≤ (C.filter (· ≤ 136)).card)
    (hc : ∀ z ∈ (Icc 274 545).erase 544,
      (∃ a ∈ full C, ∃ b ∈ full C, a+b=z) ∨
      (∃ a ∈ full C, ∃ b ∈ full C, a+z=b)) : False := by
  let L := C.filter (· ≤ 136)
  change 11 ≤ L.card at hlo
  have hLC : L ⊆ C := filter_subset _ _
  have hLcard : L.card ≤ 24 := by have := card_le_card hLC; omega
  have hcover : (Icc 274 545).erase 544 ⊆
      (Hs C ∪ C.image (546 - ·)) ∪ C.image (544 - ·) := by
    intro z hz
    have hz' := (mem_Icc.mp (mem_erase.mp hz).2)
    rcases hc z hz with ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
    · exact mem_union_left _ (sum_case C hC hz' ha hb he)
    · rcases mem_union.mp (diff_case C hC hz' ha hb he) with h | h
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ h
  have hcardh : ((Icc 274 545).erase 544).card = 271 := by decide
  have ht := (card_le_card hcover).trans (card_union_le _ _)
  have hu := card_union_le (Hs C) (C.image (546 - ·))
  have hi : (C.image (546 - ·)).card ≤ C.card := card_image_le
  have hj : (C.image (544 - ·)).card ≤ C.card := card_image_le
  have hs := surviving_pair_count C L hLC h1
  change (Hs C).card ≤ _ at hs
  have hc2 := Nat.two_mul_choose_two (L.card + 1)
  have hsq : 121 ≤ L.card * L.card := Nat.mul_self_le_mul_self hlo
  have hlower : 79 ≤ Nat.choose (L.card + 1) 2 + (24-L.card) := by
    have he : L.card + 1 - 1 = L.card := by omega
    rw [he] at hc2
    have hp : 24 - L.card + L.card = 24 := by omega
    nlinarith
  have hc25 : Nat.choose 25 2 = 300 := by decide
  rw [hcardh] at ht
  simp only [hcard] at hi hj hs
  rw [hc25] at hs
  omega

theorem force_one (C : Finset ℕ) (hC : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272)
    (hc : (∃ a ∈ full C, ∃ b ∈ full C, a+b=545) ∨
      (∃ a ∈ full C, ∃ b ∈ full C, a+545=b)) : 1 ∈ C := by
  rcases hc with ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
  · simp only [full, mem_insert] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    all_goals try omega
    all_goals try (have := hC a ha; have := hC b hb; omega)
    · have := hC b hb
      have : b=1 := by omega
      simpa [this] using hb
    · have := hC a ha
      have : a=1 := by omega
      simpa [this] using ha
  · simp only [full, mem_insert] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    all_goals try omega
    all_goals try (have := hC b hb; omega)
    · have := hC a ha
      have : a=1 := by omega
      simpa [this] using ha

open ClassicalSchur MixedPairCore TerminalSaturation546 TerminalClosure546

set_option maxRecDepth 4096 in
theorem word_exclusion {c : Word} (hp : Proper 546 c) (hs : Saturated c)
    (ht : 544 ∈ terminal c)
    (hone : ∀ z ∈ terminal c, 274 ≤ z → z ≤ 545 → z = 544)
    (hk : (terminal c).card = 26)
    (hl : 11 ≤ ((terminal c).filter (· ≤ 136)).card) : False := by
  let B := terminal c
  let C := B.filter (· ≤ 272)
  have hmid : 273 ∉ B := by
    intro h
    have he := (mem_sites.mp h).2.2
    exact hp 273 273 (by decide) (by decide) (by decide) ⟨rfl, by simpa using he⟩
  have htop : 546 ∈ B := mem_terminal c
  have hb : B = full C := by
    ext z
    constructor
    · intro hz
      have ⟨z1,z2,_⟩ := mem_sites.mp hz
      by_cases hl : z ≤ 272
      · simp [full, C, hz, hl]
      by_cases ht : z = 546
      · simp [full, ht]
      have hzmid : z ≠ 273 := by intro he; subst z; exact hmid hz
      have : z = 544 := hone z hz (by omega) (by omega)
      simp [full, this]
    · intro hz
      simp only [full, mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact ht
      · exact htop
      · exact (mem_filter.mp hz).1
  have hC : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272 := by
    intro x hx
    exact ⟨(mem_sites.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hc : ∀ z ∈ (Icc 274 545).erase 544,
      (∃ a ∈ full C, ∃ b ∈ full C, a+b=z) ∨
      (∃ a ∈ full C, ∃ b ∈ full C, a+z=b) := by
    intro z hz
    have hz' := mem_Icc.mp (mem_erase.mp hz).2
    rcases hs z (by omega) (by omega) with he | hblock
    · have hm : z ∈ B := mem_sites.mpr ⟨by omega, by omega, he⟩
      have ht' := hone z hm hz'.1 hz'.2
      exact ((mem_erase.mp hz).1 ht').elim
    · rcases hblock with ⟨a,ha,b,hbb,he⟩ | ⟨a,ha,b,hbb,he⟩ | hdouble
      · exact Or.inl ⟨a,hb ▸ ha,b,hb ▸ hbb,he⟩
      · exact Or.inr ⟨a,hb ▸ ha,b,hb ▸ hbb,he⟩
      · have := (mem_sites.mp hdouble).2.1
        omega
  have h1 := force_one C hC (hc 545 (by decide))
  have hcardC : C.card = 24 := by
    have htC : 544 ∉ C := by intro h; have := hC 544 h; omega
    have htC' : 546 ∉ C := by intro h; have := hC 546 h; omega
    change B.card = 26 at hk
    rw [hb, full, card_insert_of_notMem (by simp [htC]), card_insert_of_notMem htC'] at hk
    omega
  have hlC : 11 ≤ (C.filter (· ≤ 136)).card := by
    have eq : C.filter (· ≤ 136) = B.filter (· ≤ 136) := by
      ext x
      simp only [C, mem_filter]
      constructor
      · rintro ⟨⟨h,_⟩,hl⟩
        exact ⟨h,hl⟩
      · rintro ⟨h,hl⟩
        exact ⟨⟨h,by omega⟩,hl⟩
    rwa [eq]
  exact excluded C hC h1 hcardC hlC hc

end ClassicalSchur.TerminalOneHigh546
