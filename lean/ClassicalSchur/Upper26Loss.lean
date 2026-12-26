/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Coverage
import ClassicalSchur.Upper26SetBridge

/-!
# Truncated weighted loss for maximal terminal sets

Use the weight capped at 303 in the token-cover bound and keep each spill pair explicitly.
-/

namespace ClassicalSchur.Upper26Loss
open Finset TerminalTokens546 TerminalInequality546 Upper26Coverage

/-- Weight assigned to a site by the truncated coverage argument. -/
def weight (z : ℕ) : ℕ := min z 303

/-- Amount lost from a single full-weight slot. -/
def deficit (z : ℕ) : ℕ := 303 - weight z

/-- Four potential slots for each non-endpoint member: the member and its
complement, its half if even, and its double if below the midpoint. -/
def singleDeficit (x : ℕ) : ℕ :=
  deficit x + deficit (546-x) +
    (if x % 2 = 0 then deficit (x/2) else 303) +
    if x < 273 then deficit (2*x) else 303

/-- Two potential slots for each distinct pair: the positive difference and
sum. Overflowing sums are charged separately. -/
def pairDeficit (p : ℕ × ℕ) : ℕ := deficit (p.2 - p.1) + deficit (p.1 + p.2)

private theorem weight_deficit (z : ℕ) : weight z + deficit z = 303 := by
  unfold deficit weight
  have := min_le_right z 303
  omega

private theorem single_balance (x : ℕ) : single weight x + singleDeficit x = 4 * 303 := by
  have h1 := weight_deficit x
  have h2 := weight_deficit (546 - x)
  have h3 := weight_deficit (x / 2)
  have h4 := weight_deficit (2 * x)
  simp only [single, singleDeficit]
  split <;> split <;> omega

private theorem pair_balance (p : ℕ × ℕ) :
    (weight (p.2 - p.1) + weight (p.1 + p.2)) + pairDeficit p = 2 * 303 := by
  have h1 := weight_deficit (p.2 - p.1)
  have h2 := weight_deficit (p.1 + p.2)
  simp only [pairDeficit]
  omega

/-- The target's 544 weighted sites have this exact total. -/
theorem target_weight : target weight = 119109 := by
  decide +kernel

/-- Every spill sum is above 546 and therefore has the full capped weight. -/
theorem spill_weight (A : Finset ℕ) :
    ∑ p ∈ spillPairs A, weight (p.1 + p.2) = 303 * (spillPairs A).card := by
  calc
    _ = ∑ _p ∈ spillPairs A, 303 := by
      refine sum_congr rfl fun p hp => ?_
      have hp := (mem_filter.mp hp).2
      simp only [weight]
      omega
    _ = _ := by simp [mul_comm]

/-- The total deficit, together with the full charge for overflowing sums,
is bounded by the capacity of all single and pair slots minus the weighted
coverage target. -/
theorem covered_loss (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h273 : 273 ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) :
    let A := B.erase 546
    (∑ x ∈ A, singleDeficit x) + (∑ p ∈ ltPairs A, pairDeficit p) +
      303 * (spillPairs A).card + 119109 ≤
        4 * 303 * A.card + 2 * 303 * (ltPairs A).card := by
  dsimp only
  let A := B.erase 546
  have hs : (∑ x ∈ A, single weight x) + (∑ x ∈ A, singleDeficit x) =
      4 * 303 * A.card := by
    rw [← sum_add_distrib]
    simp [single_balance, mul_comm]
  have hp : (∑ p ∈ ltPairs A, (weight (p.2 - p.1) + weight (p.1 + p.2))) +
      (∑ p ∈ ltPairs A, pairDeficit p) = 2 * 303 * (ltPairs A).card := by
    rw [← sum_add_distrib]
    simp [pair_balance, mul_comm]
  have hc := basic_of_cover B hB h273 hcover weight
  dsimp only at hc
  change target weight + repeats A weight + ∑ p ∈ spillPairs A, weight (p.1 + p.2) ≤
    ∑ x ∈ A, single weight x + ∑ p ∈ ltPairs A, (weight (p.2-p.1) + weight (p.1+p.2)) at hc
  rw [target_weight, spill_weight] at hc
  change (∑ x ∈ A, singleDeficit x) + (∑ p ∈ ltPairs A, pairDeficit p) +
      303 * (spillPairs A).card + 119109 ≤ _
  dsimp only [A] at hs hp hc ⊢
  omega

/-- At size 26, the token balance has exactly 700 slots. -/
theorem covered_loss_25 (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (h273 : 273 ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) :
    let A := B.erase 546
    (∑ x ∈ A, singleDeficit x) + (∑ p ∈ ltPairs A, pairDeficit p) +
      303 * (spillPairs A).card ≤ 92991 := by
  dsimp only
  let A := B.erase 546
  have hA : A.card = 25 := by simp [A, h546, hcard]
  have hpair := ltPairs_card A
  have h := covered_loss B hB h273 hcover
  change (∑ x ∈ A, singleDeficit x) + (∑ p ∈ ltPairs A, pairDeficit p) +
      303 * (spillPairs A).card + 119109 ≤
        4 * 303 * A.card + 2 * 303 * (ltPairs A).card at h
  rw [hA] at h hpair
  change (∑ x ∈ A, singleDeficit x) + (∑ p ∈ ltPairs A, pairDeficit p) +
      303 * (spillPairs A).card ≤ 92991
  omega

/-- The three member/complement/half slots, with an absent odd half charged
at the full weight. -/
def singleCore (x : ℕ) : ℕ :=
  deficit x + deficit (546 - x) + if x % 2 = 0 then deficit (x / 2) else 303

/-- Spill pairs other than the pairs consisting entirely of high members. -/
def mixedSpill (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  spillPairs A \ ltPairs (A.filter fun x => 274 ≤ x)

/-- High-high pairs all spill, because each of their members exceeds 273. -/
theorem high_pairs_spill (A : Finset ℕ) :
    ltPairs (A.filter fun x => 274 ≤ x) ⊆ spillPairs A := by
  intro p hp
  simp only [spillPairs, ltPairs, mem_filter, mem_product] at hp ⊢
  obtain ⟨⟨⟨ha, hha⟩, ⟨hb, hhb⟩⟩, hlt⟩ := hp
  exact ⟨⟨⟨ha, hb⟩, hlt⟩, by omega⟩

/-- The capped loss bound separates the fixed high-site diagonal and
high-high spill charges from the remaining mixed spills. -/
theorem covered_loss_split (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (h273 : 273 ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) :
    let A := B.erase 546
    let H := A.filter fun x => 274 ≤ x
    (∑ x ∈ A, singleCore x) + (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) +
      (∑ p ∈ ltPairs A, pairDeficit p) + 303 * (mixedSpill A).card +
      303 * H.card + 303 * (ltPairs H).card ≤ 92991 := by
  dsimp only
  let A := B.erase 546
  let H := A.filter fun x => 274 ≤ x
  have hmid : 273 ∉ A := fun hx => h273 (mem_erase.mp hx).2
  have hsingle : (∑ x ∈ A, singleDeficit x) =
      (∑ x ∈ A, singleCore x) + (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) +
      303 * H.card := by
    simp only [singleDeficit, singleCore, sum_add_distrib]
    have hh : (∑ x ∈ A, if x < 273 then deficit (2*x) else 303) =
        (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) + 303 * H.card := by
      rw [sum_ite]
      have hf : A.filter (fun x => ¬ x < 273) = H := by
        ext x
        simp only [H, mem_filter]
        constructor <;> rintro ⟨hx, h⟩
        · exact ⟨hx, by have hn : x ≠ 273 := fun e => hmid (e ▸ hx); omega⟩
        · exact ⟨hx, by omega⟩
      rw [hf]
      simp [mul_comm]
    omega
  have hspill : (spillPairs A).card = (mixedSpill A).card + (ltPairs H).card := by
    have hh := card_sdiff_add_card_inter (spillPairs A) (ltPairs H)
    rw [inter_eq_right.mpr (high_pairs_spill A)] at hh
    exact hh.symm
  have h := covered_loss_25 B hcard h546 hB h273 hcover
  change (∑ x ∈ A, singleDeficit x) + (∑ p ∈ ltPairs A, pairDeficit p) +
      303 * (spillPairs A).card ≤ 92991 at h
  rw [hsingle, hspill] at h
  change (∑ x ∈ A, singleCore x) + (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) +
      (∑ p ∈ ltPairs A, pairDeficit p) + 303 * (mixedSpill A).card +
      303 * H.card + 303 * (ltPairs H).card ≤ 92991
  omega

/-- For fifteen high members the fixed diagonal and high-high charges occupy
120 slots, leaving a 56631 loss budget. -/
theorem covered_loss_split_15 (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (h273 : 273 ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B)
    (hhigh : ((B.erase 546).filter fun x => 274 ≤ x).card = 15) :
    let A := B.erase 546
    (∑ x ∈ A, singleCore x) + (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) +
      (∑ p ∈ ltPairs A, pairDeficit p) + 303 * (mixedSpill A).card ≤ 56631 := by
  dsimp only
  let A := B.erase 546
  let H := A.filter fun x => 274 ≤ x
  have hc := ltPairs_card H
  change H.card = 15 at hhigh
  rw [hhigh] at hc
  have hc' : (ltPairs H).card = 105 := by omega
  have h := covered_loss_split B hcard h546 hB h273 hcover
  change (∑ x ∈ A, singleCore x) + (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) +
      (∑ p ∈ ltPairs A, pairDeficit p) + 303 * (mixedSpill A).card +
      303 * H.card + 303 * (ltPairs H).card ≤ 92991 at h
  rw [hhigh, hc'] at h
  change (∑ x ∈ A, singleCore x) + (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) +
      (∑ p ∈ ltPairs A, pairDeficit p) + 303 * (mixedSpill A).card ≤ 56631
  omega

/-- For sixteen high members the fixed diagonal and high-high charges occupy
136 slots, leaving a 51783 loss budget. -/
theorem covered_loss_split_16 (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (h273 : 273 ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B)
    (hhigh : ((B.erase 546).filter fun x => 274 ≤ x).card = 16) :
    let A := B.erase 546
    (∑ x ∈ A, singleCore x) + (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) +
      (∑ p ∈ ltPairs A, pairDeficit p) + 303 * (mixedSpill A).card ≤ 51783 := by
  dsimp only
  let A := B.erase 546
  let H := A.filter fun x => 274 ≤ x
  have hc := ltPairs_card H
  change H.card = 16 at hhigh
  rw [hhigh] at hc
  have hc' : (ltPairs H).card = 120 := by omega
  have h := covered_loss_split B hcard h546 hB h273 hcover
  change (∑ x ∈ A, singleCore x) + (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) +
      (∑ p ∈ ltPairs A, pairDeficit p) + 303 * (mixedSpill A).card +
      303 * H.card + 303 * (ltPairs H).card ≤ 92991 at h
  rw [hhigh, hc'] at h
  change (∑ x ∈ A, singleCore x) + (∑ x ∈ A.filter (fun x => x < 273), deficit (2*x)) +
      (∑ p ∈ ltPairs A, pairDeficit p) + 303 * (mixedSpill A).card ≤ 51783
  omega

/-- Each mixed overflowing pair corresponds to one low site with a smaller
reflected high site. -/
theorem mixedSpill_card_eq (A : Finset ℕ)
    (hmem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a + b ≠ 546) :
    (mixedSpill A).card =
      ∑ a ∈ Upper26SetBridge.lowSites A,
        (Upper26SetBridge.initialSites (Upper26SetBridge.reflectedSites A) a).card := by
  classical
  let L := Upper26SetBridge.lowSites A
  let H := Upper26SetBridge.reflectedSites A
  let I := (L ×ˢ H).filter fun p => p.2 < p.1
  obtain ⟨hlow, hhigh, hdis, hparts⟩ := Upper26SetBridge.terminal_partition A hmem hsum
  have hbij : (mixedSpill A).card = I.card := by
    refine card_bij (fun p _ => (p.1, 546-p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [mixedSpill, spillPairs, ltPairs, mem_sdiff, mem_filter, mem_product] at hp
      obtain ⟨⟨⟨⟨ha,hb⟩,hlt⟩,hover⟩, hnot⟩ := hp
      have hbnd := hmem p.2 hb
      have habnd := hmem p.1 ha
      have halow : p.1 ≤ 272 := by
        by_contra h
        have haHigh : 274 ≤ p.1 := by omega
        have hbHigh : 274 ≤ p.2 := by omega
        exact hnot ⟨⟨⟨ha,haHigh⟩,⟨hb,hbHigh⟩⟩,hlt⟩
      have hbhigh : 274 ≤ p.2 := by omega
      simp only [I, mem_filter, mem_product]
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · exact mem_filter.mpr ⟨ha, halow⟩
      · exact mem_image.mpr ⟨p.2, mem_filter.mpr ⟨hb, hbhigh⟩, rfl⟩
    · intro p hp r hr eq
      have hp' : p ∈ ltPairs A := (mem_filter.mp (mem_sdiff.mp hp).1).1
      have hr' : r ∈ ltPairs A := (mem_filter.mp (mem_sdiff.mp hr).1).1
      have hb := hmem p.2 (mem_product.mp (mem_filter.mp hp').1).2
      have hd := hmem r.2 (mem_product.mp (mem_filter.mp hr').1).2
      simp only [Prod.mk.injEq] at eq
      apply Prod.ext eq.1
      omega
    · rintro ⟨a,b⟩ hab
      simp only [I, mem_filter, mem_product] at hab
      obtain ⟨⟨ha,hb⟩,hlt⟩ := hab
      obtain ⟨h, hh, he⟩ := mem_image.mp hb
      obtain ⟨hhA, hhHigh⟩ := mem_filter.mp hh
      have hhb := hmem h hhA
      have haA := (mem_filter.mp ha).1
      have hal := (mem_filter.mp ha).2
      refine ⟨(a,h), ?_, ?_⟩
      · simp only [mixedSpill, spillPairs, ltPairs, mem_sdiff, mem_filter, mem_product]
        refine ⟨⟨⟨⟨haA,hhA⟩, by omega⟩, by omega⟩, ?_⟩
        intro hn
        have := hn.1.1.2
        omega
      · simp only [Prod.mk.injEq]
        exact ⟨True.intro, he⟩
  rw [hbij]
  have hI : I.card = ∑ a ∈ L, (H.filter fun b => b < a).card := by
    simp only [I, card_eq_sum_ones, sum_filter, sum_product]
  rw [hI]
  refine sum_congr rfl fun a ha => ?_
  have eq : H.filter (fun b => b < a) = Upper26SetBridge.initialSites H a := by
    ext b
    simp only [Upper26SetBridge.initialSites, mem_filter]
    constructor
    · intro h
      exact ⟨h.1, by omega⟩
    · intro h
      have hne : b ≠ a := fun he => (disjoint_left.mp hdis) (he ▸ ha) h.1
      exact ⟨h.1, by omega⟩
  rw [eq]

/-- The slot deficit can be expressed directly as a truncated subtraction. -/
theorem deficit_eq_sub (z : ℕ) : deficit z = 303 - z := by
  unfold deficit weight
  omega

/-- The finite program's single-site cost removes y exactly for each odd
member. -/
theorem single_eq_core (x y : ℕ) :
    Upper26Finite.single x y = (singleCore x : ℤ) - ((x % 2 : ℕ) : ℤ) * y := by
  have hmod := Nat.mod_two_eq_zero_or_one x
  unfold Upper26Finite.single Upper26Finite.loss singleCore
  simp only [deficit_eq_sub]
  rcases hmod with h | h
  · simp [h]
  · simp [h]
    omega

/-- Sum over the earlier class using its low members and reflected high
members. The reflected high index is mapped back to its original site. -/
theorem sum_terminal_partition (A : Finset ℕ)
    (hmem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273) (f : ℕ → ℤ) :
    ∑ x ∈ A, f x =
      (∑ x ∈ Upper26SetBridge.lowSites A, f x) +
      ∑ b ∈ Upper26SetBridge.reflectedSites A, f (546-b) := by
  classical
  let L := Upper26SetBridge.lowSites A
  let H := A.filter fun a => 274 ≤ a
  have hpart : A.filter (fun a => ¬ a ≤ 272) = H := by
    ext a
    simp only [H, mem_filter]
    constructor <;> rintro ⟨ha, hb⟩
    · exact ⟨ha, by have := hmem a ha; omega⟩
    · exact ⟨ha, by omega⟩
  have hsum := sum_filter_add_sum_filter_not A (fun x => x ≤ 272) f
  rw [hpart] at hsum
  have hreflect : (∑ b ∈ Upper26SetBridge.reflectedSites A, f (546-b)) = ∑ x ∈ H, f x := by
    change (∑ b ∈ H.image (fun a => 546-a), f (546-b)) = _
    rw [sum_image]
    · apply sum_congr rfl
      intro x hx
      have h := hmem x (mem_filter.mp hx).1
      congr 1
      omega
    · intro x hx y hy he
      have hx' := hmem x (mem_filter.mp hx).1
      have hy' := hmem y (mem_filter.mp hy).1
      change 546-x = 546-y at he
      omega
  change ∑ x ∈ A, f x = (∑ x ∈ L, f x) + ∑ b ∈ Upper26SetBridge.reflectedSites A, f (546-b)
  rw [hreflect]
  exact hsum.symm

private theorem sum_ordered (S : Finset ℕ) {k : ℕ} (h : S.card = k) (f : ℕ → ℤ) :
    ∑ a ∈ S, f a = ∑ i : Fin k, f (S.orderEmbOfFin h i) := by
  conv_lhs => rw [← image_orderEmbOfFin_univ S h]
  rw [sum_image (by intro a _ b _ e; exact (S.orderEmbOfFin h).injective e)]

/-- The dynamic-program site charge is the single-site loss plus the mixed
spill charge, less y for every odd class member. -/
theorem siteCharge_eq_loss (A : Finset ℕ)
    (hmem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a + b ≠ 546)
    {p q : ℕ} (hp : (Upper26SetBridge.lowSites A).card = p)
    (hq : (Upper26SetBridge.reflectedSites A).card = q) (y : ℕ) :
    Upper26SetBridge.siteCharge (Upper26SetBridge.lowSites A)
      (Upper26SetBridge.reflectedSites A) hp hq y =
      ((∑ x ∈ A, singleCore x : ℕ) : ℤ) + (303 * (mixedSpill A).card : ℕ) -
        ((∑ x ∈ A, x % 2 : ℕ) : ℤ) * y := by
  let L := Upper26SetBridge.lowSites A
  let H := Upper26SetBridge.reflectedSites A
  have hsingle := sum_terminal_partition A hmem (fun x => (singleCore x : ℤ))
  change ∑ x ∈ A, (singleCore x : ℤ) =
    (∑ x ∈ L, (singleCore x : ℤ)) + ∑ b ∈ H, (singleCore (546-b) : ℤ) at hsingle
  rw [sum_ordered L hp, sum_ordered H hq] at hsingle
  have hodd := sum_terminal_partition A hmem (fun x => ((x % 2 : ℕ) : ℤ))
  change ∑ x ∈ A, ((x % 2 : ℕ) : ℤ) =
    (∑ x ∈ L, ((x % 2 : ℕ) : ℤ)) + ∑ b ∈ H, (((546-b) % 2 : ℕ) : ℤ) at hodd
  rw [sum_ordered L hp, sum_ordered H hq] at hodd
  have hinv := mixedSpill_card_eq A hmem hsum
  change (mixedSpill A).card = ∑ x ∈ L, (Upper26SetBridge.initialSites H x).card at hinv
  have hinv' : (∑ i : Fin p, (((Upper26SetBridge.initialSites H (L.orderEmbOfFin hp i)).card * 303 : ℕ) : ℤ)) =
      ((303 * (mixedSpill A).card : ℕ) : ℤ) := by
    rw [hinv]
    push_cast
    rw [mul_sum, sum_ordered L hp]
    apply sum_congr rfl
    intro i _
    ring
  change Upper26SetBridge.siteCharge L H hp hq y = _
  unfold Upper26SetBridge.siteCharge
  simp only [single_eq_core, sum_sub_distrib]
  push_cast at hinv' ⊢
  rw [hinv']
  simp only [← sum_mul]
  push_cast at hsingle hodd ⊢
  rw [hsingle, hodd]
  ring

/-- Once the pair loss is bounded by the pair and low-double deficits,
the 16-high-site coverage budget bounds the dynamic-program charges. -/
theorem site_budget_16 (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (h273 : 273 ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B)
    (hmem : ∀ x ∈ B.erase 546, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273)
    (hsum : ∀ a ∈ B.erase 546, ∀ b ∈ B.erase 546, a + b ≠ 546)
    (hhigh : ((B.erase 546).filter fun x => 274 ≤ x).card = 16)
    {p q : ℕ} (hp : (Upper26SetBridge.lowSites (B.erase 546)).card = p)
    (hq : (Upper26SetBridge.reflectedSites (B.erase 546)).card = q)
    (pair : ℤ)
    (hpair : pair ≤ ((∑ x ∈ (B.erase 546).filter (fun x => x < 273), deficit (2*x)) +
      (∑ r ∈ ltPairs (B.erase 546), pairDeficit r) : ℕ)) :
    Upper26SetBridge.siteCharge (Upper26SetBridge.lowSites (B.erase 546))
      (Upper26SetBridge.reflectedSites (B.erase 546)) hp hq 0 + pair ≤ 51783 := by
  have h := covered_loss_split_16 B hcard h546 hB h273 hcover hhigh
  have hz : ((∑ x ∈ B.erase 546, singleCore x : ℕ) : ℤ) +
      ((∑ x ∈ (B.erase 546).filter (fun x => x < 273), deficit (2*x) : ℕ) : ℤ) +
      ((∑ r ∈ ltPairs (B.erase 546), pairDeficit r : ℕ) : ℤ) +
      (303 * (mixedSpill (B.erase 546)).card : ℕ) ≤ 51783 := by
    exact_mod_cast h
  rw [siteCharge_eq_loss (B.erase 546) hmem hsum hp hq 0]
  push_cast at hz hpair ⊢
  norm_num
  omega

/-- The q=15 budget additionally subtracts 80 for each of at least eight odd
members, leaving the 55991 bound used by the finite check. -/
theorem site_budget_15 (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (h273 : 273 ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B)
    (hmem : ∀ x ∈ B.erase 546, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273)
    (hsum : ∀ a ∈ B.erase 546, ∀ b ∈ B.erase 546, a + b ≠ 546)
    (hhigh : ((B.erase 546).filter fun x => 274 ≤ x).card = 15)
    (hodd : 8 ≤ ∑ x ∈ B.erase 546, x % 2)
    {p q : ℕ} (hp : (Upper26SetBridge.lowSites (B.erase 546)).card = p)
    (hq : (Upper26SetBridge.reflectedSites (B.erase 546)).card = q)
    (pair : ℤ)
    (hpair : pair ≤ ((∑ x ∈ (B.erase 546).filter (fun x => x < 273), deficit (2*x)) +
      (∑ r ∈ ltPairs (B.erase 546), pairDeficit r) : ℕ)) :
    Upper26SetBridge.siteCharge (Upper26SetBridge.lowSites (B.erase 546))
      (Upper26SetBridge.reflectedSites (B.erase 546)) hp hq 80 + pair ≤ 55991 := by
  have h := covered_loss_split_15 B hcard h546 hB h273 hcover hhigh
  have hz : ((∑ x ∈ B.erase 546, singleCore x : ℕ) : ℤ) +
      ((∑ x ∈ (B.erase 546).filter (fun x => x < 273), deficit (2*x) : ℕ) : ℤ) +
      ((∑ r ∈ ltPairs (B.erase 546), pairDeficit r : ℕ) : ℤ) +
      (303 * (mixedSpill (B.erase 546)).card : ℕ) ≤ 56631 := by
    exact_mod_cast h
  have ho : (8 : ℤ) ≤ ((∑ x ∈ B.erase 546, x % 2 : ℕ) : ℤ) := by exact_mod_cast hodd
  rw [siteCharge_eq_loss (B.erase 546) hmem hsum hp hq 80]
  push_cast at hz ho hpair ⊢
  omega

end ClassicalSchur.Upper26Loss
