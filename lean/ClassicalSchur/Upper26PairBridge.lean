/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Loss

/-! # Pair-loss bridge for the upper-26 certificate -/

namespace ClassicalSchur.Upper26SetBridge
open Finset Upper26DPSound

private theorem sum_ordered (S : Finset ℕ) {k : ℕ} (h : S.card = k) (f : ℕ → ℤ) :
    ∑ a ∈ S, f a = ∑ i : Fin k, f (S.orderEmbOfFin h i) := by
  conv_lhs => rw [← image_orderEmbOfFin_univ S h]
  rw [sum_image (by intro a _ b _ e; exact (S.orderEmbOfFin h).injective e)]

/-- Integer and natural descriptions of the 303-capped deficit agree. -/
theorem deficit_hinge (z : ℕ) : (Upper26Loss.deficit z : ℤ) =
    Upper26Cuts.hinge (303 - (z : ℤ)) := by
  unfold Upper26Loss.deficit Upper26Loss.weight Upper26Cuts.hinge
  have := min_le_right z 303
  rcases le_total z 303 with h | h
  · rw [min_eq_left h, max_eq_right]
    · have he : ((303-z : ℕ) : ℤ) + (z : ℤ) = 303 := by
        exact_mod_cast (Nat.sub_add_cancel h)
      omega
    · have : (z : ℤ) ≤ 303 := by exact_mod_cast h
      omega
  · rw [min_eq_right h, Nat.sub_self, Nat.cast_zero, max_eq_left]
    have : (303 : ℤ) ≤ z := by exact_mod_cast h
    omega

/-- Sum an arbitrary pair function on a sorted finite set. -/
theorem sum_ltPairs_ordered (S : Finset ℕ) {k : ℕ} (h : S.card = k)
    (f : ℕ → ℕ → ℤ) :
    (∑ p ∈ TerminalTokens546.ltPairs S, f p.1 p.2) =
    ∑ i : Fin k, ∑ j : Fin k,
      if i < j then f (S.orderEmbOfFin h i) (S.orderEmbOfFin h j) else 0 := by
  simp only [TerminalTokens546.ltPairs, sum_filter, sum_product]
  rw [sum_ordered S h]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ordered S h]
  refine sum_congr rfl fun j _ => ?_
  simp

/-- Non-endpoint pairs split into low-low, high-high, and low-high pairs. -/
theorem ltPairs_partition (A : Finset ℕ)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273) :
    TerminalTokens546.ltPairs A =
      TerminalTokens546.ltPairs (lowSites A) ∪
      TerminalTokens546.ltPairs (A.filter fun a => 274 ≤ a) ∪
      (lowSites A ×ˢ (A.filter fun a => 274 ≤ a)) := by
  ext ⟨a,b⟩
  simp only [TerminalTokens546.ltPairs, lowSites, mem_filter, mem_product, mem_union]
  constructor
  · rintro ⟨⟨ha,hb⟩,hab⟩
    have hma := hmem a ha
    have hmb := hmem b hb
    by_cases hla : a ≤ 272
    · by_cases hlb : b ≤ 272
      · exact Or.inl (Or.inl ⟨⟨⟨ha,hla⟩,⟨hb,hlb⟩⟩,hab⟩)
      · exact Or.inr ⟨⟨ha,hla⟩,hb,by omega⟩
    · exact Or.inl (Or.inr ⟨⟨⟨ha,by omega⟩,⟨hb,by omega⟩⟩,hab⟩)
  · rintro (h | h)
    · rcases h with h | h
      · exact ⟨⟨h.1.1.1,h.1.2.1⟩,h.2⟩
      · exact ⟨⟨h.1.1.1,h.1.2.1⟩,h.2⟩
    · exact ⟨⟨h.1.1,h.2.1⟩,by omega⟩

/-- The three pair blocks in the low/high partition do not overlap. -/
theorem ltPairs_blocks_disjoint (A : Finset ℕ) :
    Disjoint (TerminalTokens546.ltPairs (lowSites A))
      (TerminalTokens546.ltPairs (A.filter fun a => 274 ≤ a)) ∧
    Disjoint (TerminalTokens546.ltPairs (lowSites A) ∪
      TerminalTokens546.ltPairs (A.filter fun a => 274 ≤ a))
      (lowSites A ×ˢ (A.filter fun a => 274 ≤ a)) := by
  constructor <;> rw [disjoint_left] <;> rintro ⟨a,b⟩ hp hq
  · simp only [TerminalTokens546.ltPairs, lowSites, mem_filter, mem_product] at hp hq
    omega
  · simp only [TerminalTokens546.ltPairs, lowSites, mem_filter, mem_product, mem_union] at hp hq
    rcases hp with hp | hp <;> omega

/-- Low-low pair deficits become the two affine hinge losses. -/
theorem low_pair_deficit (a b : ℕ) (ha : a ≤ b) :
    (Upper26Loss.pairDeficit (a,b) : ℤ) =
      Upper26Cuts.hinge (303 + (a : ℤ) - b) + Upper26Cuts.hinge (303 - (a : ℤ) - b) := by
  unfold Upper26Loss.pairDeficit
  push_cast
  rw [deficit_hinge, deficit_hinge]
  have h : ((b-a : ℕ) : ℤ) = (b:ℤ) - a := by omega
  rw [h]
  push_cast
  congr 1 <;> congr 1 <;> ring

/-- Reflected high-high pairs have zero sum deficit. -/
theorem high_pair_deficit (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 272) :
    (Upper26Loss.pairDeficit (546-b,546-a) : ℤ) =
      Upper26Cuts.hinge (303 + (a : ℤ) - b) := by
  unfold Upper26Loss.pairDeficit
  have hz : Upper26Loss.deficit (546-b + (546-a)) = 0 := by
    unfold Upper26Loss.deficit Upper26Loss.weight
    have hm : min (546-b + (546-a)) 303 = 303 := min_eq_right (by omega)
    rw [hm, Nat.sub_self]
  rw [hz, add_zero, deficit_hinge]
  have he : (546-a) - (546-b) = b-a := by omega
  rw [he]
  have h : ((b-a : ℕ) : ℤ) = (b:ℤ) - a := by omega
  rw [h]
  congr 1; ring

/-- A mixed low/high pair gives the two reflected affine hinge losses. -/
theorem mixed_pair_deficit (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a ≤ 272) (hb' : b ≤ 272) :
    (Upper26Loss.pairDeficit (a,546-b) : ℤ) =
      Upper26Cuts.hinge ((b : ℤ) + a - 243) +
      Upper26Cuts.hinge ((b : ℤ) - a - 243) := by
  unfold Upper26Loss.pairDeficit
  push_cast
  rw [deficit_hinge, deficit_hinge]
  have h1 : (((546-b)-a : ℕ) : ℤ) = 546 - (b : ℤ) - a := by omega
  have h2 : ((a+(546-b) : ℕ) : ℤ) = (a:ℤ) + 546 - b := by omega
  rw [h1, h2]
  congr 1 <;> congr 1 <;> ring

/-- The diagonal low sum gives its own hinge loss. -/
theorem double_deficit (a : ℕ) : (Upper26Loss.deficit (2*a) : ℤ) =
    Upper26Cuts.hinge (303 - (a : ℤ) - a) := by
  rw [deficit_hinge]
  push_cast
  congr 1; ring

/-- Pair-deficit sums split into low-low, high-high and mixed contributions. -/
theorem pairDeficit_sum_partition (A : Finset ℕ)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273) :
    (∑ p ∈ TerminalTokens546.ltPairs A, (Upper26Loss.pairDeficit p : ℤ)) =
      (∑ p ∈ TerminalTokens546.ltPairs (lowSites A), (Upper26Loss.pairDeficit p : ℤ)) +
      (∑ p ∈ TerminalTokens546.ltPairs (A.filter fun a => 274 ≤ a),
        (Upper26Loss.pairDeficit p : ℤ)) +
      ∑ p ∈ (lowSites A ×ˢ (A.filter fun a => 274 ≤ a)),
        (Upper26Loss.pairDeficit p : ℤ) := by
  rw [ltPairs_partition A hmem, sum_union (ltPairs_blocks_disjoint A).2,
    sum_union (ltPairs_blocks_disjoint A).1]

private theorem high_of_reflected {A : Finset ℕ}
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273) {x : ℕ}
    (hx : x ∈ reflectedSites A) : 546 - x ∈ A.filter (fun a => 274 ≤ a) := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨ha, hh⟩ := mem_filter.mp ha
  have hb := hmem a ha
  rw [show 546 - (546-a) = a by omega]
  exact mem_filter.mpr ⟨ha,hh⟩

private theorem reflected_of_high {A : Finset ℕ} {x : ℕ}
    (hx : x ∈ A.filter (fun a => 274 ≤ a)) : 546-x ∈ reflectedSites A :=
  mem_image.mpr ⟨x,hx,rfl⟩

/-- Reflection reverses the order of high sites and preserves pair sums. -/
theorem sum_high_reflected (A : Finset ℕ)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273) (f : ℕ × ℕ → ℤ) :
    (∑ p ∈ TerminalTokens546.ltPairs (A.filter fun a => 274 ≤ a), f p) =
    ∑ p ∈ TerminalTokens546.ltPairs (reflectedSites A), f (546-p.2, 546-p.1) := by
  symm
  refine sum_bij (fun p _ => (546-p.2,546-p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    simp only [TerminalTokens546.ltPairs, mem_filter, mem_product] at hp ⊢
    have ha := high_of_reflected hmem hp.1.1
    have hb := high_of_reflected hmem hp.1.2
    -- Bounds of the reflected sites use only interval membership.
    have ha' : 1 ≤ a ∧ a ≤ 272 := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp.1.1
      have hv' := hmem v (mem_filter.mp hv).1
      have hh := (mem_filter.mp hv).2
      omega
    have hb' : 1 ≤ b ∧ b ≤ 272 := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp.1.2
      have hv' := hmem v (mem_filter.mp hv).1
      have hh := (mem_filter.mp hv).2
      omega
    exact ⟨⟨mem_filter.mp hb,mem_filter.mp ha⟩,by omega⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    simp only [TerminalTokens546.ltPairs, mem_filter, mem_product] at hp hq
    simp only [Prod.mk.injEq] at he ⊢
    have ha : a ≤ 272 := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp.1.1
      have hh := (mem_filter.mp hv).2
      omega
    have hb : b ≤ 272 := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp.1.2
      have hh := (mem_filter.mp hv).2
      omega
    have hc : c ≤ 272 := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hq.1.1
      have hh := (mem_filter.mp hv).2
      omega
    have hd : d ≤ 272 := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hq.1.2
      have hh := (mem_filter.mp hv).2
      omega
    omega
  · rintro ⟨a,b⟩ hp
    simp only [TerminalTokens546.ltPairs, mem_filter, mem_product] at hp
    have ha := hmem a hp.1.1.1
    have hb := hmem b hp.1.2.1
    refine ⟨(546-b,546-a), ?_, ?_⟩
    · simp only [TerminalTokens546.ltPairs, mem_filter, mem_product]
      refine ⟨⟨reflected_of_high (mem_filter.mpr hp.1.2),reflected_of_high (mem_filter.mpr hp.1.1)⟩,by omega⟩
    · simp only [Prod.mk.injEq]
      constructor <;> omega
  · intro p hp
    rfl

/-- Summing over reflected high sites is the same as summing over the
original high members. -/
theorem sum_high_sites_reflected (A : Finset ℕ)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273) (f : ℕ → ℤ) :
    (∑ a ∈ A.filter (fun a => 274 ≤ a), f a) =
      ∑ b ∈ reflectedSites A, f (546-b) := by
  unfold reflectedSites
  rw [sum_image]
  · refine sum_congr rfl fun a ha => ?_
    have h := hmem a (mem_filter.mp ha).1
    rw [show 546-(546-a) = a by omega]
  · intro a ha b hb he
    have ha' := hmem a (mem_filter.mp ha).1
    have hb' := hmem b (mem_filter.mp hb).1
    change 546-a = 546-b at he
    omega

/-- The mixed block expressed in the increasing low and reflected lists. -/
theorem sum_mixed_ordered (A : Finset ℕ)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273)
    {p q : ℕ} (hp : (lowSites A).card = p) (hq : (reflectedSites A).card = q)
    (f : ℕ × ℕ → ℤ) :
    (∑ x ∈ (lowSites A ×ˢ (A.filter fun a => 274 ≤ a)), f x) =
      ∑ i : Fin p, ∑ j : Fin q,
        f ((lowSites A).orderEmbOfFin hp i, 546 - (reflectedSites A).orderEmbOfFin hq j) := by
  rw [sum_product, sum_ordered (lowSites A) hp]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_high_sites_reflected A hmem, sum_ordered (reflectedSites A) hq]

/-- Sum of low-low distinct-pair deficits in sorted-list coordinates. -/
theorem low_pairs_value (A : Finset ℕ) {p : ℕ} (hp : (lowSites A).card = p) :
    (∑ x ∈ TerminalTokens546.ltPairs (lowSites A), (Upper26Loss.pairDeficit x : ℤ)) =
      ∑ i : Fin p, ∑ j : Fin p, if i < j then
        Upper26Cuts.hinge (303 + ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) +
        Upper26Cuts.hinge (303 - ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) else 0 := by
  change (∑ x ∈ TerminalTokens546.ltPairs (lowSites A),
    (Upper26Loss.pairDeficit (x.1,x.2) : ℤ)) = _
  rw [sum_ltPairs_ordered (lowSites A) hp (fun a b => (Upper26Loss.pairDeficit (a,b) : ℤ))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rename_i hij
    have h := ((lowSites A).orderEmbOfFin hp).monotone (le_of_lt hij)
    exact low_pair_deficit _ _ h
  · rfl

/-- Sum of high-high pair deficits in reflected sorted-list coordinates. -/
theorem high_pairs_value (A : Finset ℕ)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273)
    {q : ℕ} (hq : (reflectedSites A).card = q) :
    (∑ x ∈ TerminalTokens546.ltPairs (A.filter fun a => 274 ≤ a),
      (Upper26Loss.pairDeficit x : ℤ)) =
      ∑ i : Fin q, ∑ j : Fin q, if i < j then
        Upper26Cuts.hinge (303 + ((reflectedSites A).orderEmbOfFin hq i : ℤ) -
          (reflectedSites A).orderEmbOfFin hq j) else 0 := by
  rw [sum_high_reflected A hmem]
  change (∑ x ∈ TerminalTokens546.ltPairs (reflectedSites A),
    (Upper26Loss.pairDeficit (546-x.2,546-x.1) : ℤ)) = _
  rw [sum_ltPairs_ordered (reflectedSites A) hq (fun a b => (Upper26Loss.pairDeficit (546-b,546-a) : ℤ))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rename_i hij
    let e := (reflectedSites A).orderEmbOfFin hq
    have hi : 1 ≤ e i ∧ e i ≤ 272 := by
      have hi := orderEmbOfFin_mem (reflectedSites A) hq i
      obtain ⟨a, ha, he⟩ := mem_image.mp hi
      have hb := hmem a (mem_filter.mp ha).1
      have hh := (mem_filter.mp ha).2
      dsimp only [e]
      omega
    have hj : 1 ≤ e j ∧ e j ≤ 272 := by
      have hj := orderEmbOfFin_mem (reflectedSites A) hq j
      obtain ⟨a, ha, he⟩ := mem_image.mp hj
      have hb := hmem a (mem_filter.mp ha).1
      have hh := (mem_filter.mp ha).2
      dsimp only [e]
      omega
    exact high_pair_deficit (e i) (e j) hi.1 (e.monotone (le_of_lt hij)) hj.2
  · rfl

/-- Sum of mixed pair deficits in low and reflected sorted-list coordinates. -/
theorem mixed_pairs_value (A : Finset ℕ)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273)
    {p q : ℕ} (hp : (lowSites A).card = p) (hq : (reflectedSites A).card = q) :
    (∑ x ∈ (lowSites A ×ˢ (A.filter fun a => 274 ≤ a)),
      (Upper26Loss.pairDeficit x : ℤ)) =
      Finset.univ.sum (fun i : Fin p => Finset.univ.sum (fun j : Fin q =>
        Upper26Cuts.hinge (((reflectedSites A).orderEmbOfFin hq j : ℤ) +
          (lowSites A).orderEmbOfFin hp i - 243) +
        Upper26Cuts.hinge (((reflectedSites A).orderEmbOfFin hq j : ℤ) -
          (lowSites A).orderEmbOfFin hp i - 243))) := by
  rw [sum_mixed_ordered A hmem hp hq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let a := (lowSites A).orderEmbOfFin hp i
  let b := (reflectedSites A).orderEmbOfFin hq j
  have ha : 1 ≤ a ∧ a ≤ 272 := by
    have ha := orderEmbOfFin_mem (lowSites A) hp i
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact ⟨(hmem a ha).1,hb⟩
  have hb : 1 ≤ b ∧ b ≤ 272 := by
    have hb := orderEmbOfFin_mem (reflectedSites A) hq j
    obtain ⟨v,hv,he⟩ := mem_image.mp hb
    have hv' := hmem v (mem_filter.mp hv).1
    have hh := (mem_filter.mp hv).2
    dsimp only [b]
    omega
  exact mixed_pair_deficit a b ha.1 hb.1 ha.2 hb.2

/-- The low diagonal deficits in sorted-list coordinates. -/
theorem low_diagonal_value (A : Finset ℕ) {p : ℕ} (hp : (lowSites A).card = p) :
    (∑ a ∈ A.filter (fun a => a < 273), (Upper26Loss.deficit (2*a) : ℤ)) =
      ∑ i : Fin p, Upper26Cuts.hinge (303 - ((lowSites A).orderEmbOfFin hp i : ℤ) -
        (lowSites A).orderEmbOfFin hp i) := by
  have heq : A.filter (fun a => a < 273) = lowSites A := by
    ext a
    simp only [lowSites, mem_filter]
    constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨ha,by omega⟩
  rw [heq, sum_ordered (lowSites A) hp]
  exact sum_congr rfl fun i _ => double_deficit _

private theorem upper_triangle_split {n : ℕ} (f : Fin n → Fin n → ℤ) :
    (∑ i, ∑ j, if i ≤ j then f i j else 0) =
      (∑ i, ∑ j, if i < j then f i j else 0) + ∑ i, f i i := by
  have h (i j : Fin n) : (if i ≤ j then f i j else 0) =
      (if i < j then f i j else 0) + (if i = j then f i j else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, ne_of_lt hij, le_of_lt hij]
    · subst j
      simp
    · simp [ne_of_gt hij, not_le_of_gt hij, not_lt_of_ge (le_of_lt hij)]
  simp_rw [h, sum_add_distrib]
  simp

/-- The pair-loss expression is exactly the sum of the low double deficits
and all distinct-pair deficits of the non-endpoint terminal members. -/
theorem pairLoss_eq_deficits (A : Finset ℕ)
    (hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273)
    {p q : ℕ} (hp : (lowSites A).card = p) (hq : (reflectedSites A).card = q) :
    Upper26Cuts.pairLoss
      (fun i => ((lowSites A).orderEmbOfFin hp i : ℤ))
      (fun j => ((reflectedSites A).orderEmbOfFin hq j : ℤ)) =
    (∑ a ∈ A.filter (fun a => a < 273), (Upper26Loss.deficit (2*a) : ℤ)) +
    (∑ x ∈ TerminalTokens546.ltPairs A, (Upper26Loss.pairDeficit x : ℤ)) := by
  rw [pairDeficit_sum_partition A hmem, low_diagonal_value A hp,
    low_pairs_value A hp, high_pairs_value A hmem hq, mixed_pairs_value A hmem hp hq]
  unfold Upper26Cuts.pairLoss
  rw [upper_triangle_split]
  have hsplit :
      (∑ i : Fin p, ∑ j : Fin p, if i < j then
        Upper26Cuts.hinge (303 + ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) +
        Upper26Cuts.hinge (303 - ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) else 0) =
      (∑ i : Fin p, ∑ j : Fin p, if i < j then
        Upper26Cuts.hinge (303 + ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) else 0) +
      (∑ i : Fin p, ∑ j : Fin p, if i < j then
        Upper26Cuts.hinge (303 - ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) else 0) := by
    have h (i j : Fin p) : (if i < j then
        Upper26Cuts.hinge (303 + ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) +
        Upper26Cuts.hinge (303 - ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) else 0) =
        (if i < j then Upper26Cuts.hinge (303 + ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) else 0) +
        (if i < j then Upper26Cuts.hinge (303 - ((lowSites A).orderEmbOfFin hp i : ℤ) -
          (lowSites A).orderEmbOfFin hp j) else 0) := by split <;> simp_all
    simp_rw [h, sum_add_distrib]
  rw [hsplit]
  ring

end ClassicalSchur.Upper26SetBridge
