/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalCapacity546
import ClassicalSchur.TerminalParity546
import ClassicalSchur.TerminalHighLow546

/-!
Refined global coverage for terminal classes of saturated proper six-color words
on [1, 546]. These declarations do not assert the corresponding bounds for
arbitrary saturated sum-free sets.
-/

namespace ClassicalSchur.TerminalCoverageRefined546
open Finset MixedPairCore TerminalSaturation546 TerminalParity546

/-- Only sums inside the original interval can block sites there. -/
def validSums (A : Finset ℕ) : Finset ℕ :=
  sums (A.erase 546) ∩ Icc 1 546

def lows (A : Finset ℕ) : Finset ℕ := A.filter (· ≤ 272)
def highs (A : Finset ℕ) : Finset ℕ := A.filter (fun x => 274 ≤ x ∧ x ≤ 545)

/-- Each valid sum uses two low sites or one high and one low site. -/
theorem validSums_subset {c : Word} (hp : Proper 546 c) :
    let A := sites c (c 546)
    validSums A ⊆ sums (lows A) ∪
      ((highs A ×ˢ lows A).image fun q => q.1 + q.2) := by
  let A := sites c (c 546)
  have hmid : 273 ∉ A := by
    intro h
    have he := (mem_sites.mp h).2.2
    exact hp 273 273 (by decide) (by decide) (by decide) ⟨rfl, by simpa using he⟩
  dsimp only
  intro z hz
  obtain ⟨hsum, hz⟩ := mem_inter.mp hz
  obtain ⟨⟨a,b⟩, hab, heq⟩ := mem_image.mp hsum
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  obtain ⟨ha546,ha⟩ := mem_erase.mp ha
  obtain ⟨hb546,hb⟩ := mem_erase.mp hb
  have ha' := mem_sites.mp ha
  have hb' := mem_sites.mp hb
  have hz' := mem_Icc.mp hz
  have ha273 : a ≠ 273 := by intro h; subst a; exact hmid ha
  have hb273 : b ≠ 273 := by intro h; subst b; exact hmid hb
  by_cases hal : a ≤ 272
  · by_cases hbl : b ≤ 272
    · exact mem_union_left _ (mem_image.mpr ⟨(a,b),mem_product.mpr
        ⟨mem_filter.mpr ⟨ha,hal⟩,mem_filter.mpr ⟨hb,hbl⟩⟩,heq⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(b,a),mem_product.mpr
        ⟨mem_filter.mpr ⟨hb,by omega⟩,mem_filter.mpr ⟨ha,hal⟩⟩,by omega⟩)
  · have hbl : b ≤ 272 := by omega
    exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_filter.mpr ⟨ha,by omega⟩,mem_filter.mpr ⟨hb,hbl⟩⟩,heq⟩)

theorem validSums_card {c : Word} (hp : Proper 546 c) :
    let A := sites c (c 546)
    2 * (validSums A).card ≤
      (lows A).card * ((lows A).card + 1) + 2 * (highs A).card * (lows A).card := by
  let A := sites c (c 546)
  have hs := card_le_card (validSums_subset hp)
  change (validSums A).card ≤ (sums (lows A) ∪
    ((highs A ×ˢ lows A).image fun q => q.1 + q.2)).card at hs
  have hu := card_union_le (sums (lows A))
    ((highs A ×ˢ lows A).image fun q => q.1 + q.2)
  have hi : (((highs A ×ˢ lows A).image fun q => q.1 + q.2)).card ≤
      (highs A).card * (lows A).card := card_image_le.trans_eq (card_product _ _)
  have hl := sums_card (lows A)
  change 2 * (validSums A).card ≤
    (lows A).card * ((lows A).card + 1) + 2 * (highs A).card * (lows A).card
  nlinarith

/-- A half obstruction comes from an even terminal site. -/
theorem terminal_cover {c : Word} (hs : Saturated c) :
    Icc 1 546 ⊆
      ((sites c (c 546) ∪ validSums (sites c (c 546))) ∪
        gaps (sites c (c 546))) ∪ (evens (sites c (c 546))).image (· / 2) := by
  intro z hz
  obtain ⟨hz1,hz2⟩ := mem_Icc.mp hz
  rcases hs z hz1 hz2 with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_sites.mpr ⟨hz1,hz2,h⟩)))
  rcases h with ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩ | h
  · have ha' := mem_sites.mp ha
    have hb' := mem_sites.mp hb
    have ha0 : a ≠ 546 := by omega
    have hb0 : b ≠ 546 := by omega
    have hm : z ∈ validSums (sites c (c 546)) := by
      apply mem_inter.mpr
      exact ⟨mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_erase.mpr ⟨ha0,ha⟩,
        mem_erase.mpr ⟨hb0,hb⟩⟩,he⟩, hz⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ hm))
  · have he' : gap a b = z := by unfold gap; omega
    have hm : z ∈ gaps (sites c (c 546)) :=
      mem_erase.mpr ⟨by omega,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he'⟩⟩
    exact mem_union_left _ (mem_union_right _ hm)
  · have he : 2*z ∈ evens (sites c (c 546)) := by simp [evens, h]
    exact mem_union_right _ (mem_image.mpr ⟨2*z,he,by omega⟩)

/-- Global blocking capacity, retaining the actual number of valid sums. -/
theorem capacity {c : Word} (hs : Saturated c) :
    let A := sites c (c 546)
    2 * (546 - A.card) ≤
      2 * (validSums A).card + A.card * (A.card - 1) + 2 * (evens A).card := by
  let A := sites c (c 546)
  have hA : A.card ≤ 546 := by
    have hsub : A ⊆ Icc 1 546 := by
      intro x hx
      exact mem_Icc.mpr ⟨(mem_sites.mp hx).1, (mem_sites.mp hx).2.1⟩
    have h := card_le_card hsub
    simpa using h
  have hc := card_le_card (terminal_cover hs)
  change (Icc (1 : ℕ) 546).card ≤
    (((A ∪ validSums A) ∪ gaps A) ∪ (evens A).image (· / 2)).card at hc
  simp only [Nat.card_Icc] at hc
  have h1 := card_union_le ((A ∪ validSums A) ∪ gaps A) ((evens A).image (· / 2))
  have h2 := card_union_le (A ∪ validSums A) (gaps A)
  have h3 := card_union_le A (validSums A)
  have h4 : ((evens A).image (· / 2)).card ≤ (evens A).card := card_image_le
  have hg := gaps_card A
  change 2 * (546 - A.card) ≤ 2 * (validSums A).card + A.card * (A.card - 1) + 2 * (evens A).card
  omega

/-- Refined coverage bound using the low/high partition. -/
theorem high_low_capacity {c : Word} (hp : Proper 546 c) (hs : Saturated c) :
    let A := sites c (c 546)
    2 * (546 - A.card) ≤
      A.card * (A.card - 1) + (lows A).card * ((lows A).card + 1) +
        2 * (highs A).card * (lows A).card + 2 * (evens A).card := by
  have hc := capacity hs
  have hsum := validSums_card hp
  dsimp only at hc hsum ⊢
  nlinarith

/-- At terminal size 25, at most thirteen sites lie strictly above 273 and below 546. -/
theorem highs_card_le_13_of_card_eq_25 {c : Word} (hp : Proper 546 c) (hs : Saturated c)
    (hk : (sites c (c 546)).card = 25) : (highs (sites c (c 546))).card ≤ 13 := by
  let A := sites c (c 546)
  let m := (lows A).card
  let h := (highs A).card
  let e := (evens A).card
  have hpart := TerminalHighLow546.terminal_card_partition hp
  change A.card = 1 + m + h at hpart
  have hcap := high_low_capacity hp hs
  change 2 * (546 - A.card) ≤ A.card * (A.card - 1) + m * (m + 1) +
    2 * h * m + 2 * e at hcap
  have he : e ≤ A.card := card_le_card (filter_subset _ _)
  change A.card = 25 at hk
  rw [hk] at hcap
  change h ≤ 13
  by_contra hh
  have hm : m ≤ 10 := by omega
  interval_cases m <;> norm_num at * <;> omega

/-- At terminal size 26, at most sixteen sites lie strictly above 273 and below 546. -/
theorem highs_card_le_16_of_card_eq_26 {c : Word} (hp : Proper 546 c) (hs : Saturated c)
    (hk : (sites c (c 546)).card = 26) : (highs (sites c (c 546))).card ≤ 16 := by
  let A := sites c (c 546)
  let m := (lows A).card
  let h := (highs A).card
  let e := (evens A).card
  have hpart := TerminalHighLow546.terminal_card_partition hp
  change A.card = 1 + m + h at hpart
  have hcap := high_low_capacity hp hs
  change 2 * (546 - A.card) ≤ A.card * (A.card - 1) + m * (m + 1) +
    2 * h * m + 2 * e at hcap
  have hpar := (saturated_parity_of_card_le_26 c hs (by omega)).1
  have hpar' := parity_partition A
  change 4 ≤ (odds A).card at hpar
  change (odds A).card + e = A.card at hpar'
  change A.card = 26 at hk
  rw [hk] at hcap
  change h ≤ 16
  by_contra hh
  have hm : m ≤ 8 := by omega
  interval_cases m <;> norm_num at * <;> omega

end ClassicalSchur.TerminalCoverageRefined546

namespace ClassicalSchur.TerminalCoverageRefined546
open Finset MixedPairCore TerminalSaturation546 TerminalParity546

/-- Uniform constraint on high sites from coverage and the three-odd-sites bound. -/
theorem high_card_quadratic {c : Word} (hp : Proper 546 c) (hs : Saturated c)
    (hk : (sites c (c 546)).card ≤ 35) :
    let A := sites c (c 546)
    (highs A).card * ((highs A).card + 1) + 1098 ≤
      2 * A.card * A.card + 2 * A.card := by
  let A := sites c (c 546)
  let m := (lows A).card
  let h := (highs A).card
  let e := (evens A).card
  have hpart := TerminalHighLow546.terminal_card_partition hp
  change A.card = 1 + m + h at hpart
  have hcap := high_low_capacity hp hs
  change 2 * (546 - A.card) ≤ A.card * (A.card - 1) + m * (m + 1) +
    2 * h * m + 2 * e at hcap
  have hpar := (saturated_parity_of_card_le_35 c hs hk).1
  have hpar' := parity_partition A
  change 3 ≤ (odds A).card at hpar
  change (odds A).card + e = A.card at hpar'
  change A.card ≤ 35 at hk
  have hpred : A.card - 1 + 1 = A.card := by omega
  have hsub : 546 - A.card + A.card = 546 := by omega
  change h * (h + 1) + 1098 ≤ 2 * A.card * A.card + 2 * A.card
  nlinarith
end ClassicalSchur.TerminalCoverageRefined546

namespace ClassicalSchur.TerminalCoverageRefined546
open Finset MixedPairCore TerminalSaturation546

def highSiteLimit (k : ℕ) : ℕ :=
  if k = 25 then 13 else if k = 26 then 16 else if k = 27 then 19
  else if k = 28 then 22 else if k = 29 then 24
  else if k = 30 then 27 else 29

theorem high_card_table {c : Word} (hp : Proper 546 c) (hs : Saturated c)
    (hklo : 25 ≤ (sites c (c 546)).card) (hkhi : (sites c (c 546)).card ≤ 31) :
    (highs (sites c (c 546))).card ≤ highSiteLimit (sites c (c 546)).card := by
  let A := sites c (c 546)
  let k := A.card
  let h := (highs A).card
  have hk35 : (sites c (c 546)).card ≤ 35 := by omega
  have hq := high_card_quadratic hp hs hk35
  change h * (h + 1) + 1098 ≤ 2 * k * k + 2 * k at hq
  have h26 : k = 26 → h ≤ 16 := by
    intro heq
    exact highs_card_le_16_of_card_eq_26 hp hs heq
  change 25 ≤ k at hklo
  change k ≤ 31 at hkhi
  change h ≤ highSiteLimit k
  interval_cases k <;> norm_num [highSiteLimit] at * <;> nlinarith
end ClassicalSchur.TerminalCoverageRefined546
