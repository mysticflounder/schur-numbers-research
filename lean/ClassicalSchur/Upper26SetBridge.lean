/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26DPSound
import ClassicalSchur.Upper26Cut16
import ClassicalSchur.TerminalHigh546
import ClassicalSchur.Upper26HighCapacity

/-!
# Terminal-set and two-list dynamic-program bridge

The low sites and the reflections of the high sites form disjoint finite sets.
The path visits each possible coordinate in order.
-/

namespace ClassicalSchur.Upper26SetBridge

open Finset Upper26DPSound

/-- Sites at most x in a finite set. -/
def initialSites (S : Finset ℕ) (x : ℕ) : Finset ℕ := S.filter (· ≤ x)

private theorem prefix_succ (S : Finset ℕ) (x : ℕ) :
    initialSites S (x + 1) = if x + 1 ∈ S then insert (x + 1) (initialSites S x) else initialSites S x := by
  by_cases h : x + 1 ∈ S
  · ext a
    simp only [h, ite_true, initialSites, mem_filter, mem_insert]
    constructor
    · rintro ⟨ha, hb⟩
      by_cases he : a = x+1
      · exact Or.inl he
      · exact Or.inr ⟨ha, by omega⟩
    · rintro (rfl | ⟨ha, hb⟩)
      · exact ⟨h, le_rfl⟩
      · exact ⟨ha, by omega⟩
  · ext a
    simp only [h, ite_false, initialSites, mem_filter]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨ha, ?_⟩
      have : a ≠ x+1 := fun e => h (e ▸ ha)
      omega
    · rintro ⟨ha, hb⟩
      exact ⟨ha, by omega⟩

private theorem prefix_zero (S : Finset ℕ) (h : 0 ∉ S) : initialSites S 0 = ∅ := by
  ext a
  simp only [initialSites, mem_filter, notMem_empty, iff_false]
  intro ⟨ha, hb⟩
  have : a = 0 := by omega
  subst a
  exact h ha

private theorem prefix_succ_mem (S : Finset ℕ) (x : ℕ) (hx : x + 1 ∈ S) :
    (initialSites S (x+1)).card = (initialSites S x).card + 1 := by
  rw [prefix_succ, ite_eq_left hx, card_insert_of_notMem]
  simp [initialSites]

private theorem prefix_succ_not_mem (S : Finset ℕ) (x : ℕ) (hx : x + 1 ∉ S) :
    initialSites S (x+1) = initialSites S x := by
  rw [prefix_succ, ite_eq_right hx]

/-- Cost of the unique path that inserts sites from L and H as they appear. -/
def setCost (lowCost highCost : ℕ → ℕ → ℕ → ℤ) (L H : Finset ℕ) : ℕ → ℤ
  | 0 => 0
  | x + 1 =>
      setCost lowCost highCost L H x +
        if x+1 ∈ L then lowCost (x+1) (initialSites L (x+1)).card (initialSites H (x+1)).card
        else if x+1 ∈ H then highCost (x+1) (initialSites L (x+1)).card (initialSites H (x+1)).card
        else 0

/-- Disjoint sets supply a path through the DP with the stated cumulative cost. -/
theorem path_of_sets (lowCost highCost : ℕ → ℕ → ℕ → ℤ)
    (L H : Finset ℕ) (hdisj : Disjoint L H) (hL : 0 ∉ L) (hH : 0 ∉ H) (x : ℕ) :
    Path lowCost highCost x (initialSites L x).card (initialSites H x).card
      (setCost lowCost highCost L H x) := by
  induction x with
  | zero => simpa [prefix_zero L hL, prefix_zero H hH, setCost] using Path.start (lowCost := lowCost) (highCost := highCost)
  | succ x ih =>
    by_cases hl : x+1 ∈ L
    · have hh : x+1 ∉ H := by
        intro hh
        exact (disjoint_left.mp hdisj) hl hh
      rw [setCost, ite_eq_left hl, prefix_succ_mem L x hl, prefix_succ_not_mem H x hh]
      exact Path.low ih
    · rw [setCost, ite_eq_right hl, prefix_succ_not_mem L x hl]
      by_cases hh : x+1 ∈ H
      · rw [ite_eq_left hh, prefix_succ_mem H x hh]
        exact Path.high ih
      · rw [ite_eq_right hh, prefix_succ_not_mem H x hh, add_zero]
        exact Path.skip ih

/-- Low members of the class preceding the endpoint. -/
def lowSites (A : Finset ℕ) : Finset ℕ := A.filter (· ≤ 272)

/-- Reflections of members strictly between the midpoint and the endpoint. -/
def reflectedSites (A : Finset ℕ) : Finset ℕ :=
  (A.filter (fun a => 274 ≤ a)).image (546 - ·)

/-- A terminal class, with 546 removed, supplies disjoint sets in 1–272.
The final identity states that the two sets account for every earlier member. -/
theorem terminal_partition (A : Finset ℕ)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a + b ≠ 546) :
    (∀ x ∈ lowSites A, 1 ≤ x ∧ x ≤ 272) ∧
    (∀ x ∈ reflectedSites A, 1 ≤ x ∧ x ≤ 272) ∧
    Disjoint (lowSites A) (reflectedSites A) ∧
    (lowSites A).card + (reflectedSites A).card = A.card := by
  have hlow : ∀ x ∈ lowSites A, 1 ≤ x ∧ x ≤ 272 := by
    intro x hx
    obtain ⟨hx, hl⟩ := mem_filter.mp hx
    exact ⟨(hmem x hx).1, hl⟩
  have hhigh : ∀ x ∈ reflectedSites A, 1 ≤ x ∧ x ≤ 272 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hh⟩ := mem_filter.mp ha
    have hb := hmem a ha
    omega
  have hdis : Disjoint (lowSites A) (reflectedSites A) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨hx, hl⟩ := mem_filter.mp hx
    obtain ⟨a, ha, he⟩ := mem_image.mp hy
    obtain ⟨ha, hh⟩ := mem_filter.mp ha
    have hb := hmem a ha
    have hs := hsum x hx a ha
    omega
  have hinj : Set.InjOn (fun a : ℕ => 546-a) (A.filter fun a => 274 ≤ a) := by
    intro a ha b hb eq
    have ha := hmem a (mem_filter.mp ha).1
    have hb := hmem b (mem_filter.mp hb).1
    change 546 - a = 546 - b at eq
    omega
  have hcard : (reflectedSites A).card = (A.filter fun a => 274 ≤ a).card :=
    card_image_of_injOn hinj
  have hsplit : (A.filter fun a => a ≤ 272).card + (A.filter fun a => 274 ≤ a).card = A.card := by
    have h := card_filter_add_card_filter_not (s := A) (fun a => a ≤ 272)
    have he : A.filter (fun a => ¬ a ≤ 272) = A.filter (fun a => 274 ≤ a) := by
      ext a
      simp only [mem_filter]
      constructor <;> rintro ⟨ha, hb⟩
      · exact ⟨ha, by have := hmem a ha; omega⟩
      · exact ⟨ha, by omega⟩
    rwa [he] at h
  exact ⟨hlow, hhigh, hdis, by simpa [lowSites, hcard] using hsplit⟩

private theorem initialSites_eq (S : Finset ℕ) (x : ℕ) (h : ∀ a ∈ S, a ≤ x) :
    initialSites S x = S := by
  ext a
  simp only [initialSites, mem_filter]
  exact ⟨fun h => h.1, fun ha => ⟨ha, h a ha⟩⟩

/-- The q=15 dynamic program bounds the path built from any two disjoint
finite sets of the required sizes inside the site interval. -/
theorem minimum15_le_sets (L H : Finset ℕ)
    (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 272)
    (hH : ∀ x ∈ H, 1 ≤ x ∧ x ≤ 272)
    (hdis : Disjoint L H) (hcardL : L.card = 10) (hcardH : H.card = 15) :
    Upper26Finite.minimum 10 15 80 255 11761860 Upper26Finite.low15 Upper26Finite.high15 ≤
      11761860 + setCost (lowPrice 80 255 Upper26Finite.low15)
        (highPrice 80 255 Upper26Finite.high15) L H 272 := by
  have hzL : 0 ∉ L := fun h => by have := hL 0 h; omega
  have hzH : 0 ∉ H := fun h => by have := hH 0 h; omega
  have hp := path_of_sets (lowPrice 80 255 Upper26Finite.low15)
    (highPrice 80 255 Upper26Finite.high15) L H hdis hzL hzH 272
  rw [initialSites_eq L 272 (fun x hx => (hL x hx).2),
    initialSites_eq H 272 (fun x hx => (hH x hx).2), hcardL, hcardH] at hp
  exact minimum15_le_path hp

/-- When the 25 earlier members have 15 high members, the two-list
DP bounds the path associated with the terminal set. -/
theorem minimum15_le_terminal (A : Finset ℕ) (hcard : A.card = 25)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a + b ≠ 546)
    (hhigh : (reflectedSites A).card = 15) :
    Upper26Finite.minimum 10 15 80 255 11761860 Upper26Finite.low15 Upper26Finite.high15 ≤
      11761860 + setCost (lowPrice 80 255 Upper26Finite.low15)
        (highPrice 80 255 Upper26Finite.high15) (lowSites A) (reflectedSites A) 272 := by
  obtain ⟨hL, hH, hdis, hcount⟩ := terminal_partition A hmem hsum
  apply minimum15_le_sets (lowSites A) (reflectedSites A) hL hH hdis _ hhigh
  omega

/-- The path cost is the sum of the placement prices at the selected sites.
For a low site, the high counter is the number of reflected high sites that
have already appeared. -/
theorem setCost_eq_sum (lowCost highCost : ℕ → ℕ → ℕ → ℤ)
    (L H : Finset ℕ) (hdis : Disjoint L H) (hL : 0 ∉ L) (hH : 0 ∉ H) (x : ℕ) :
    setCost lowCost highCost L H x =
      (∑ a ∈ initialSites L x, lowCost a (initialSites L a).card (initialSites H a).card) +
      (∑ b ∈ initialSites H x, highCost b (initialSites L b).card (initialSites H b).card) := by
  induction x with
  | zero => simp [setCost, prefix_zero L hL, prefix_zero H hH]
  | succ x ih =>
    rw [setCost, ih, prefix_succ, prefix_succ]
    by_cases hl : x+1 ∈ L <;> by_cases hh : x+1 ∈ H <;> simp only [hl, hh, ite_true, ite_false]
    · exact ((disjoint_left.mp hdis) hl hh).elim
    · have hLnew : x + 1 ∉ initialSites L x := by simp [initialSites]
      rw [sum_insert hLnew]
      simp only [prefix_succ, hl, hh, ite_true, ite_false]
      omega
    · have hHnew : x + 1 ∉ initialSites H x := by simp [initialSites]
      rw [sum_insert hHnew]
      simp only [prefix_succ, hl, hh, ite_true, ite_false]
      omega
    · simp

/-- The position of a site in the sorted list is its prefix cardinality. -/
theorem initialSites_card_orderEmb (S : Finset ℕ) {k : ℕ} (hcard : S.card = k)
    (i : Fin k) :
    (initialSites S (S.orderEmbOfFin hcard i)).card = i.val + 1 := by
  let e := S.orderEmbOfFin hcard
  have heq : initialSites S (e i) = (Iic i).image e := by
    ext a
    simp only [initialSites, mem_filter, mem_image, mem_Iic]
    constructor
    · rintro ⟨ha, hb⟩
      have hr : a ∈ Set.range e := by simpa [e] using ha
      obtain ⟨j, rfl⟩ := hr
      exact ⟨j, (e.le_iff_le).mp hb, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by simp [e], e.monotone hj⟩
  change (initialSites S (e i)).card = i.val + 1
  rw [heq, card_image_of_injective _ e.injective]
  simp

/-- The q=16 dynamic program bounds the path built from any two disjoint
finite sets of the required sizes inside the site interval. -/
theorem minimum16_le_sets (L H : Finset ℕ)
    (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 272)
    (hH : ∀ x ∈ H, 1 ≤ x ∧ x ≤ 272)
    (hdis : Disjoint L H) (hcardL : L.card = 9) (hcardH : H.card = 16) :
    Upper26Finite.minimum 9 16 0 2 92646 Upper26Finite.low16 Upper26Finite.high16 ≤
      92646 + setCost (lowPrice 0 2 Upper26Finite.low16)
        (highPrice 0 2 Upper26Finite.high16) L H 272 := by
  have hzL : 0 ∉ L := fun h => by have := hL 0 h; omega
  have hzH : 0 ∉ H := fun h => by have := hH 0 h; omega
  have hp := path_of_sets (lowPrice 0 2 Upper26Finite.low16)
    (highPrice 0 2 Upper26Finite.high16) L H hdis hzL hzH 272
  rw [initialSites_eq L 272 (fun x hx => (hL x hx).2),
    initialSites_eq H 272 (fun x hx => (hH x hx).2), hcardL, hcardH] at hp
  exact minimum16_le_path hp

/-- For 25 earlier members with 16 high sites, the q=16 dynamic program
bounds the path associated with the terminal set. -/
theorem minimum16_le_terminal (A : Finset ℕ) (hcard : A.card = 25)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a + b ≠ 546)
    (hhigh : (reflectedSites A).card = 16) :
    Upper26Finite.minimum 9 16 0 2 92646 Upper26Finite.low16 Upper26Finite.high16 ≤
      92646 + setCost (lowPrice 0 2 Upper26Finite.low16)
        (highPrice 0 2 Upper26Finite.high16) (lowSites A) (reflectedSites A) 272 := by
  obtain ⟨hL, hH, hdis, hcount⟩ := terminal_partition A hmem hsum
  apply minimum16_le_sets (lowSites A) (reflectedSites A) hL hH hdis _ hhigh
  omega

private theorem sum_ordered (S : Finset ℕ) {k : ℕ} (h : S.card = k) (f : ℕ → ℤ) :
    ∑ a ∈ S, f a = ∑ i : Fin k, f (S.orderEmbOfFin h i) := by
  conv_lhs => rw [← image_orderEmbOfFin_univ S h]
  rw [sum_image (by intro a _ b _ e; exact (S.orderEmbOfFin h).injective e)]

/-- The dynamic-program path cost evaluated on the increasing lists.
The prefix cardinality on the high list counts inversions against a low site. -/
theorem setCost_ordered (L H : Finset ℕ) {p q y h : ℕ} (low high : Array ℤ)
    (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 272)
    (hH : ∀ x ∈ H, 1 ≤ x ∧ x ≤ 272)
    (hdis : Disjoint L H) (hp : L.card = p) (hq : H.card = q) :
    setCost (lowPrice y h low) (highPrice y h high) L H 272 =
      (Finset.univ.sum (fun i : Fin p =>
        ((L.orderEmbOfFin hp i : ℕ) : ℤ) * low[i.val]! +
        (h : ℤ) * (Upper26Finite.single (L.orderEmbOfFin hp i) y +
          ((initialSites H (L.orderEmbOfFin hp i)).card * 303 : ℕ)))) +
      (Finset.univ.sum (fun j : Fin q =>
        ((H.orderEmbOfFin hq j : ℕ) : ℤ) * high[j.val]! +
        (h : ℤ) * Upper26Finite.single (546 - (H.orderEmbOfFin hq j : ℕ)) y)) := by
  have hzL : 0 ∉ L := fun ha => by have := hL 0 ha; omega
  have hzH : 0 ∉ H := fun ha => by have := hH 0 ha; omega
  rw [setCost_eq_sum _ _ L H hdis hzL hzH,
      initialSites_eq L 272 (fun x hx => (hL x hx).2),
      initialSites_eq H 272 (fun x hx => (hH x hx).2),
      sum_ordered L hp, sum_ordered H hq]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [lowPrice, initialSites_card_orderEmb, Nat.add_sub_cancel]
  · refine sum_congr rfl fun j _ => ?_
    simp only [highPrice, initialSites_card_orderEmb, Nat.add_sub_cancel]

/-- Single-site and inversion charges in the size-26 recurrence. -/
def siteCharge (L H : Finset ℕ) {p q : ℕ} (hp : L.card = p) (hq : H.card = q)
    (y : ℕ) : ℤ :=
    (∑ i : Fin p, Upper26Finite.single (L.orderEmbOfFin hp i) y) +
    (∑ j : Fin q, Upper26Finite.single (546 - H.orderEmbOfFin hq j) y) +
    ∑ i : Fin p, ((initialSites H (L.orderEmbOfFin hp i)).card * 303 : ℕ)

/-- The recurrence cost consists of the two coefficient dot products and
exactly h copies of the single-site and inversion charges. -/
theorem setCost_split (L H : Finset ℕ) {p q y h : ℕ} (low high : Array ℤ)
    (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 272)
    (hH : ∀ x ∈ H, 1 ≤ x ∧ x ≤ 272)
    (hdis : Disjoint L H) (hp : L.card = p) (hq : H.card = q) :
    setCost (lowPrice y h low) (highPrice y h high) L H 272 =
      (∑ i : Fin p, low[i.val]! * ((L.orderEmbOfFin hp i : ℕ) : ℤ)) +
      (∑ j : Fin q, high[j.val]! * ((H.orderEmbOfFin hq j : ℕ) : ℤ)) +
      (h : ℤ) * siteCharge L H hp hq y := by
  rw [setCost_ordered L H low high hL hH hdis hp hq]
  unfold siteCharge
  simp only [mul_add, sum_add_distrib, ← mul_sum, mul_comm]
  push_cast
  have hinv : (∑ i : Fin p, (303 : ℤ) * ((initialSites H (L.orderEmbOfFin hp i)).card : ℤ)) =
      303 * (∑ i : Fin p, ((initialSites H (L.orderEmbOfFin hp i)).card : ℤ)) := by
    rw [mul_sum]
  rw [hinv]
  ring

/-- The q=16 finite minimum is bounded above by twice the sum of the
single-site, inversion and pair-loss charges of any admissible sets. -/
theorem minimum16_le_charges (L H : Finset ℕ)
    (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 272)
    (hH : ∀ x ∈ H, 1 ≤ x ∧ x ≤ 272)
    (hdis : Disjoint L H) (hp : L.card = 9) (hq : H.card = 16) :
    Upper26Finite.minimum 9 16 0 2 92646 Upper26Finite.low16 Upper26Finite.high16 ≤
      2 * (siteCharge L H hp hq 0 + Upper26Cuts.pairLoss
        (fun i => (L.orderEmbOfFin hp i : ℤ))
        (fun j => (H.orderEmbOfFin hq j : ℤ))) := by
  have hdp := minimum16_le_sets L H hL hH hdis hp hq
  rw [setCost_split L H _ _ hL hH hdis hp hq] at hdp
  have hcut := Upper26Cut16.bound
    (fun i => (L.orderEmbOfFin hp i : ℤ)) (fun j => (H.orderEmbOfFin hq j : ℤ))
  rw [Upper26Cuts.evalCoeff_expanded] at hcut
  simp only [Upper26Cut16.expected] at hcut
  change 92646 +
      (∑ i : Fin 9, Upper26Finite.low16[i.val]! * (L.orderEmbOfFin hp i : ℤ)) +
      (∑ j : Fin 16, Upper26Finite.high16[j.val]! * (H.orderEmbOfFin hq j : ℤ)) ≤ _ at hcut
  omega

/-- Reflecting high members is injective, so their number is unchanged. -/
theorem reflectedSites_card (A : Finset ℕ)
    (hmem : ∀ a ∈ A, a ≤ 545) :
    (reflectedSites A).card = (A.filter fun a => 274 ≤ a).card := by
  apply card_image_of_injOn
  intro a ha b hb eq
  have ha := hmem a (mem_filter.mp ha).1
  have hb := hmem b (mem_filter.mp hb).1
  change 546-a = 546-b at eq
  omega

/-- For a maximal terminal set with 16 high sites, the q=16 DP minimum is
at most twice the combined single-site, inversion and pair-loss charges. -/
theorem minimum16_le_maximal (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B)
    (hhigh : (TerminalParity1779.highSites 546 B).card = 16) :
    let A := B.erase 546
    let L := lowSites A
    let H := reflectedSites A
    ∃ hp : L.card = 9, ∃ hq : H.card = 16,
      Upper26Finite.minimum 9 16 0 2 92646 Upper26Finite.low16 Upper26Finite.high16 ≤
        2 * (siteCharge L H hp hq 0 + Upper26Cuts.pairLoss
          (fun i => (L.orderEmbOfFin hp i : ℤ))
          (fun j => (H.orderEmbOfFin hq j : ℤ))) := by
  let A := B.erase 546
  have hA : A.card = 25 := by simp [A, card_erase_of_mem h546, hcard]
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273 := by
    intro a ha
    obtain ⟨hne, hB⟩ := mem_erase.mp ha
    have hb := mem_Icc.mp (hm.1.1 hB)
    refine ⟨hb.1, by omega, ?_⟩
    intro e
    have hmid : 273 ∈ B := e ▸ hB
    exact hm.1.2 273 hmid 273 hmid (by simpa using h546)
  have hsum : ∀ a ∈ A, ∀ b ∈ A, a + b ≠ 546 := by
    intro a ha b hb eq
    exact hm.1.2 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 (eq ▸ h546)
  have heq : (A.filter fun a => 274 ≤ a) = TerminalParity1779.highSites 546 B := by
    ext a
    simp only [A, TerminalParity1779.highSites, mem_filter, mem_erase]
    constructor <;> rintro ⟨⟨ha, hb⟩, hc⟩ <;> exact ⟨⟨ha, hb⟩, by omega⟩
  have hq : (reflectedSites A).card = 16 := by
    rw [reflectedSites_card A (fun a ha => (hmem a ha).2.1), heq, hhigh]
  obtain ⟨hL, hH, hdis, hcount⟩ := terminal_partition A hmem hsum
  have hp : (lowSites A).card = 9 := by omega
  exact ⟨hp, hq, minimum16_le_charges (lowSites A) (reflectedSites A) hL hH hdis hp hq⟩

end ClassicalSchur.Upper26SetBridge
