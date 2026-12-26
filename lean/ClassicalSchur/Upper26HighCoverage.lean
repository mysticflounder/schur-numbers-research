/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26High
import Mathlib.Data.Sym.Card

/-! # High-site cover for size-26 terminal classes

The count of sites above 273 restricts the distribution of sites below it.
-/

namespace ClassicalSchur.Upper26HighCoverage
open Finset TerminalInsert546 TerminalParity1779

/-- The number of low members in the lower half of the low interval. -/
def smallLow (B : Finset ℕ) : Finset ℕ := B.filter fun x => x ≤ 136

/-- If 15 earlier members are high, at least four low members are at most 136. -/
theorem four_small_of_fifteen_high {B : Finset ℕ} (hcard : B.card = 26)
    (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B)
    (hhigh : (highSites 546 B).card = 15) : 4 ≤ (smallLow B).card := by
  classical
  let A := B.erase 546
  let L := A.filter fun x => x < 273
  let H := highSites 546 B
  let T := smallLow B
  let P := L.sym2 \ T.sym2
  let E := A.image fun x => if x < 273 then 546 - x else x
  let F := (L ×ˢ H).image fun p => if 274 ≤ p.2 - p.1 then p.2 - p.1 else p.2 + p.1
  let G := (T ×ˢ H).image fun p => p.2 + p.1
  let S := P.image (Sym2.lift ⟨(· + ·), Nat.add_comm⟩)
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun x hx => mem_Icc.mp (hm.1.1 hx)
  have hmid : 273 ∉ B := fun hx => hm.1.2 273 hx 273 hx (by simpa using h546)
  have hA : A.card = 25 := by simp [A, h546, hcard]
  have hpart : L.card + H.card = A.card := by
    have hp := card_filter_add_card_filter_not (s := A) (fun x => x < 273)
    have eq : A.filter (fun x => ¬ x < 273) = H := by
      ext x
      simp only [A, H, highSites, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨hne, hx⟩, h⟩
        have hneMid : x ≠ 273 := fun he => hmid (he ▸ hx)
        exact ⟨⟨hne, hx⟩, by omega⟩
      · rintro ⟨⟨hne, hx⟩, h⟩
        exact ⟨⟨hne, hx⟩, by omega⟩
    rw [eq] at hp
    exact hp
  have hH : H.card = 15 := hhigh
  have hL : L.card = 10 := by omega
  have hTsub : T ⊆ L := by
    intro x hx
    have hx' := mem_filter.mp hx
    have hneq : x ≠ 546 := by omega
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hneq, hx'.1⟩, by omega⟩
  have hTpair : T.sym2 ⊆ L.sym2 := Finset.sym2_mono hTsub
  have low_sum {a b z : ℕ} (ha : a ∈ L) (hb : b ∈ L) (he : a+b=z) (hz : 274 ≤ z) : z ∈ S := by
    refine mem_image.mpr ⟨Sym2.mk a b, mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha,hb⟩, ?_⟩, ?_⟩
    · intro h
      have hs := mk_mem_sym2_iff.mp h
      have hs₁ := (mem_filter.mp hs.1).2
      have hs₂ := (mem_filter.mp hs.2).2
      omega
    · simpa using he
  have mix_sum {a b z : ℕ} (ha : a ∈ L) (hb : b ∈ H) (he : a+b=z) (hz : z ≤ 545) : z ∈ F ∪ G := by
    by_cases hd : 274 ≤ b-a
    · have hs : a ≤ 136 := by omega
      have haT : a ∈ T := mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp ha).1).2, hs⟩
      apply mem_union_right F
      refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨haT,hb⟩, ?_⟩
      omega
    · apply mem_union_left G
      refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
      simp only [ite_eq_right hd]
      omega
  have mix_diff {a b z : ℕ} (ha : a ∈ L) (hb : b ∈ H) (he : a+z=b) (hz : 274 ≤ z) : z ∈ F := by
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
    simp only [ite_eq_left (show 274 ≤ b-a by omega)]
    omega
  have hcov : Icc 274 545 ⊆ E ∪ S ∪ F ∪ G := by
    intro z hz
    obtain ⟨hzlo, hzhi⟩ := mem_Icc.mp hz
    have hcover := (TerminalInsert546.coverage B hB hm.1.2 z (by omega) (by omega)).resolve_left (by
      intro hf
      obtain ⟨_, hn, hs⟩ := TerminalInsert546.mem_free.mp hf
      have sub : insert z B ⊆ B := hm.2 ⟨insert_subset (mem_Icc.mpr (by omega)) hm.1.1, hs⟩ (subset_insert z B)
      exact hn (sub (mem_insert_self _ _)))
    have inA {a : ℕ} (ha : a ∈ B) (hne : a ≠ 546) : a ∈ A := mem_erase.mpr ⟨hne, ha⟩
    have inL {a : ℕ} (ha : a ∈ B) (hlt : a < 273) : a ∈ L :=
      mem_filter.mpr ⟨inA ha (by omega), hlt⟩
    have inH {a : ℕ} (ha : a ∈ B) (hgt : 273 < a) (hne : a ≠ 546) : a ∈ H :=
      mem_filter.mpr ⟨inA ha hne, hgt⟩
    rcases hcover with hzB | ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩ | hd
    · apply mem_union_left G
      apply mem_union_left F
      apply mem_union_left S
      refine mem_image.mpr ⟨z, inA hzB (by omega), ?_⟩
      simp [show ¬z < 273 by omega]
    · have haB := hB a ha
      have hbB := hB b hb
      have haMid : a ≠ 273 := fun h => hmid (h ▸ ha)
      have hbMid : b ≠ 273 := fun h => hmid (h ▸ hb)
      by_cases al : a < 273
      · by_cases bl : b < 273
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (low_sum (inL ha al) (inL hb bl) he hzlo)))
        · have hh := mix_sum (inL ha al) (inH hb (by omega) (by omega)) he hzhi
          rcases mem_union.mp hh with hh | hh
          · exact mem_union_left _ (mem_union_right _ hh)
          · exact mem_union_right _ hh
      · have bl : b < 273 := by omega
        have hh := mix_sum (inL hb bl) (inH ha (by omega) (by omega)) (by omega) hzhi
        rcases mem_union.mp hh with hh | hh
        · exact mem_union_left _ (mem_union_right _ hh)
        · exact mem_union_right _ hh
    · have haB := hB a ha
      have hbB := hB b hb
      have al : a < 273 := by omega
      by_cases hb546 : b = 546
      · apply mem_union_left G
        apply mem_union_left F
        apply mem_union_left S
        refine mem_image.mpr ⟨a, inA ha (by omega), ?_⟩
        simp only [ite_eq_left al]
        omega
      · have bh : 273 < b := by omega
        exact mem_union_left _ (mem_union_right _ (mix_diff (inL ha al) (inH hb bh hb546) he hzlo))
    · have := hB (2*z) hd
      omega
  have hcardcov := card_le_card hcov
  have hU1 := card_union_le E S
  have hU2 := card_union_le (E ∪ S) F
  have hU3 := card_union_le (E ∪ S ∪ F) G
  have hE : E.card ≤ 25 := by simpa [hA] using (card_image_le : E.card ≤ A.card)
  have hS : S.card ≤ P.card := card_image_le
  have hF : F.card ≤ 150 := by
    have hh : F.card ≤ (L ×ˢ H).card := card_image_le
    simpa [hL, hH] using hh
  have hG : G.card ≤ T.card * 15 := by
    have hh : G.card ≤ (T ×ˢ H).card := card_image_le
    simpa [hH] using hh
  have hP : P.card + T.sym2.card = 55 := by
    have hh := card_sdiff_add_card_inter L.sym2 T.sym2
    rw [inter_eq_right.mpr hTpair] at hh
    change P.card + T.sym2.card = L.sym2.card at hh
    have hLs : L.sym2.card = 55 := by rw [card_sym2, hL]; decide
    omega
  have htarget : (Icc 274 545).card = 272 := by norm_num [Nat.card_Icc]
  rw [htarget] at hcardcov
  by_contra hsmall
  change ¬ 4 ≤ T.card at hsmall
  have ht : T.card ≤ 3 := by omega
  have ht3 : T.card = 3 := by omega
  have hsym : T.sym2.card = 6 := by rw [card_sym2, ht3]; decide
  omega

/-- Fifteen even high members, three even low members, and seven odd low
members cannot cover all even high sites of a maximal class of size 26. -/
theorem fifteen_even_high_impossible {B : Finset ℕ} (hcard : B.card = 26)
    (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B)
    (hhigh : (highSites 546 B).card = 15)
    (hhigh_even : ∀ x ∈ highSites 546 B, x % 2 = 0)
    (hLE : (B.filter fun x => x < 273 ∧ x % 2 = 0).card = 3)
    (hLO : (B.filter fun x => x < 273 ∧ x % 2 = 1).card = 7) : False := by
  classical
  let H := highSites 546 B
  let LE := B.filter fun x => x < 273 ∧ x % 2 = 0
  let LO := B.filter fun x => x < 273 ∧ x % 2 = 1
  let TE := B.filter fun x => x ≤ 136 ∧ x % 2 = 0
  let TO := B.filter fun x => x ≤ 136 ∧ x % 2 = 1
  let PE := LE.sym2 \ TE.sym2
  let PO := LO.sym2 \ TO.sym2
  let E := H ∪ LE.image (fun x => 546 - x)
  let S := PE.image (Sym2.lift ⟨(· + ·), Nat.add_comm⟩) ∪
    PO.image (Sym2.lift ⟨(· + ·), Nat.add_comm⟩)
  let F := (LE ×ˢ H).image fun p => if 274 ≤ p.2 - p.1 then p.2 - p.1 else p.2 + p.1
  let G := (TE ×ˢ H).image fun p => p.2 + p.1
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun x hx => mem_Icc.mp (hm.1.1 hx)
  have hmid : 273 ∉ B := fun hx => hm.1.2 273 hx 273 hx (by simpa using h546)
  have hH : H.card = 15 := hhigh
  have hle : LE.card = 3 := hLE
  have hlo : LO.card = 7 := hLO
  have teSub : TE ⊆ LE := by
    intro x hx
    simp only [TE, LE, mem_filter] at hx ⊢
    exact ⟨hx.1, by omega, hx.2.2⟩
  have toSub : TO ⊆ LO := by
    intro x hx
    simp only [TO, LO, mem_filter] at hx ⊢
    exact ⟨hx.1, by omega, hx.2.2⟩
  have tePairSub : TE.sym2 ⊆ LE.sym2 := sym2_mono teSub
  have toPairSub : TO.sym2 ⊆ LO.sym2 := sym2_mono toSub
  have low_sum {a b z : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hal : a < 273) (hbl : b < 273)
      (he : a+b=z) (hz : 274 ≤ z) (hp : z % 2 = 0) : z ∈ S := by
    by_cases haE : a % 2 = 0
    · have hbE : b % 2 = 0 := by omega
      apply mem_union_left _
      refine mem_image.mpr ⟨Sym2.mk a b, mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mk_mem_sym2_iff.mpr ⟨mem_filter.mpr ⟨ha, hal, haE⟩, mem_filter.mpr ⟨hb,hbl,hbE⟩⟩
      · intro ht
        have hs := mk_mem_sym2_iff.mp ht
        have hs₁ := (mem_filter.mp hs.1).2.1
        have hs₂ := (mem_filter.mp hs.2).2.1
        omega
      · simpa using he
    · have haO : a % 2 = 1 := by omega
      have hbO : b % 2 = 1 := by omega
      apply mem_union_right _
      refine mem_image.mpr ⟨Sym2.mk a b, mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mk_mem_sym2_iff.mpr ⟨mem_filter.mpr ⟨ha, hal, haO⟩, mem_filter.mpr ⟨hb,hbl,hbO⟩⟩
      · intro ht
        have hs := mk_mem_sym2_iff.mp ht
        have hs₁ := (mem_filter.mp hs.1).2.1
        have hs₂ := (mem_filter.mp hs.2).2.1
        omega
      · simpa using he
  have mix_sum {a b z : ℕ} (ha : a ∈ LE) (hb : b ∈ H) (he : a+b=z) (hz : z ≤ 545) : z ∈ F ∪ G := by
    by_cases hd : 274 ≤ b-a
    · have hs : a ≤ 136 := by omega
      have haT : a ∈ TE := by
        have ha' := mem_filter.mp ha
        exact mem_filter.mpr ⟨ha'.1, hs, ha'.2.2⟩
      apply mem_union_right F
      refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨haT,hb⟩, ?_⟩
      omega
    · apply mem_union_left G
      refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
      simp only [ite_eq_right hd]
      omega
  have mix_diff {a b z : ℕ} (ha : a ∈ LE) (hb : b ∈ H) (he : a+z=b) (hz : 274 ≤ z) : z ∈ F := by
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
    simp only [ite_eq_left (show 274 ≤ b-a by omega)]
    omega
  have hcov : (Icc 274 545).filter (fun z => z % 2 = 0) ⊆ E ∪ S ∪ F ∪ G := by
    intro z hz
    obtain ⟨hzI,hzE⟩ := mem_filter.mp hz
    obtain ⟨hzlo, hzhi⟩ := mem_Icc.mp hzI
    have hcover := (TerminalInsert546.coverage B hB hm.1.2 z (by omega) (by omega)).resolve_left (by
      intro hf
      obtain ⟨_, hn, hs⟩ := TerminalInsert546.mem_free.mp hf
      have sub : insert z B ⊆ B := hm.2 ⟨insert_subset (mem_Icc.mpr (by omega)) hm.1.1, hs⟩ (subset_insert z B)
      exact hn (sub (mem_insert_self _ _)))
    have inH {a : ℕ} (ha : a ∈ B) (hgt : 273 < a) (hne : a ≠ 546) : a ∈ H :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨hne, ha⟩, hgt⟩
    have inLE {a : ℕ} (ha : a ∈ B) (hlt : a < 273) (he : a % 2 = 0) : a ∈ LE :=
      mem_filter.mpr ⟨ha, hlt, he⟩
    rcases hcover with hzB | ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩ | hd
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (inH hzB (by omega) (by omega)))))
    · have haB := hB a ha
      have hbB := hB b hb
      have haMid : a ≠ 273 := fun h => hmid (h ▸ ha)
      have hbMid : b ≠ 273 := fun h => hmid (h ▸ hb)
      by_cases al : a < 273
      · by_cases bl : b < 273
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (low_sum ha hb al bl he hzlo hzE)))
        · have hbH := inH hb (by omega) (by omega)
          have aEven : a % 2 = 0 := by have := hhigh_even b hbH; omega
          have hh := mix_sum (inLE ha al aEven) hbH he hzhi
          rcases mem_union.mp hh with hh | hh
          · exact mem_union_left _ (mem_union_right _ hh)
          · exact mem_union_right _ hh
      · have bl : b < 273 := by omega
        have haH := inH ha (by omega) (by omega)
        have bEven : b % 2 = 0 := by have := hhigh_even a haH; omega
        have hh := mix_sum (inLE hb bl bEven) haH (by omega) hzhi
        rcases mem_union.mp hh with hh | hh
        · exact mem_union_left _ (mem_union_right _ hh)
        · exact mem_union_right _ hh
    · have haB := hB a ha
      have hbB := hB b hb
      have al : a < 273 := by omega
      by_cases hb546 : b = 546
      · have ae : a % 2 = 0 := by omega
        apply mem_union_left G
        apply mem_union_left F
        apply mem_union_left S
        apply mem_union_right H
        refine mem_image.mpr ⟨a, inLE ha al ae, ?_⟩
        omega
      · have bh : 273 < b := by omega
        have hbH := inH hb bh hb546
        have ae : a % 2 = 0 := by have := hhigh_even b hbH; omega
        exact mem_union_left _ (mem_union_right _ (mix_diff (inLE ha al ae) hbH he hzlo))
    · have := hB (2*z) hd
      omega
  have hcardcov := card_le_card hcov
  have hU1 := card_union_le E S
  have hU2 := card_union_le (E ∪ S) F
  have hU3 := card_union_le (E ∪ S ∪ F) G
  have hE : E.card ≤ 18 := by
    have hu := card_union_le H (LE.image (fun x => 546-x))
    have hi : (LE.image (fun x => 546-x)).card ≤ LE.card := card_image_le
    change E.card ≤ H.card + _ at hu
    omega
  have hS : S.card ≤ PE.card + PO.card := by
    have hu := card_union_le (PE.image (Sym2.lift ⟨(· + ·), Nat.add_comm⟩))
      (PO.image (Sym2.lift ⟨(· + ·), Nat.add_comm⟩))
    have he : (PE.image (Sym2.lift ⟨(· + ·), Nat.add_comm⟩)).card ≤ PE.card := card_image_le
    have ho : (PO.image (Sym2.lift ⟨(· + ·), Nat.add_comm⟩)).card ≤ PO.card := card_image_le
    change S.card ≤ _ at hu
    omega
  have hF : F.card ≤ 45 := by
    have hh : F.card ≤ (LE ×ˢ H).card := card_image_le
    simpa [hle, hH] using hh
  have hG : G.card ≤ TE.card * 15 := by
    have hh : G.card ≤ (TE ×ˢ H).card := card_image_le
    simpa [hH] using hh
  have hPE : PE.card + TE.sym2.card = 6 := by
    have hh := card_sdiff_add_card_inter LE.sym2 TE.sym2
    rw [inter_eq_right.mpr tePairSub] at hh
    change PE.card + TE.sym2.card = LE.sym2.card at hh
    have hs : LE.sym2.card = 6 := by rw [card_sym2, hle]; decide
    omega
  have hPO : PO.card + TO.sym2.card = 28 := by
    have hh := card_sdiff_add_card_inter LO.sym2 TO.sym2
    rw [inter_eq_right.mpr toPairSub] at hh
    change PO.card + TO.sym2.card = LO.sym2.card at hh
    have hs : LO.sym2.card = 28 := by rw [card_sym2, hlo]; decide
    omega
  have htarget : ((Icc 274 545).filter fun z => z % 2 = 0).card = 136 := by
    decide +kernel
  rw [htarget] at hcardcov
  have hte : TE.card ≤ 3 := by
    have ht := card_le_card teSub
    omega
  have hsmall := four_small_of_fifteen_high hcard h546 hm hhigh
  have hsplit : smallLow B ⊆ TE ∪ TO := by
    intro x hx
    have hx' := mem_filter.mp hx
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · exact mem_union_left _ (mem_filter.mpr ⟨hx'.1, hx'.2, he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx'.1, hx'.2, ho⟩)
  have hsmall' := card_le_card hsplit
  have hsmall'' := card_union_le TE TO
  by_cases ht3 : TE.card = 3
  · have htesym : TE.sym2.card = 6 := by rw [card_sym2, ht3]; decide
    have hto : 0 < TO.card := by omega
    obtain ⟨t, ht⟩ := card_pos.mp hto
    have htosym : 0 < TO.sym2.card := card_pos.mpr ⟨Sym2.mk t t, mk_mem_sym2_iff.mpr ⟨ht, ht⟩⟩
    omega
  · have ht2 : TE.card ≤ 2 := by omega
    omega

end ClassicalSchur.Upper26HighCoverage
