/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ModularSplitBound545

/-!
# A correction from the colours at the high split endpoints

The argument works for any finite palette. For labels p ≤ q, a wrapped sum
must use 546 − p. At q there are at most two candidate colours, one per
endpoint. We first count the eligible pairs
in the order of the labels. We then bound this count using only the numbers
of high endpoints of each colour, as in `research/edit-bound-545/split-endpoints.md`.
-/

namespace ClassicalSchur.ModularHighCount545

open Finset MixedPairCore

namespace General

variable {κ : ℕ}

/-- Split labels, using the same enumeration as the six-colour model. -/
def splitLabels (c : ℕ → Fin κ) : Finset ℕ :=
  ((List.range' 1 272).filter fun p => decide (c p ≠ c (546 - p))).toFinset

@[simp] theorem mem_splitLabels {c : ℕ → Fin κ} {p : ℕ} :
    p ∈ splitLabels c ↔ 1 ≤ p ∧ p ≤ 272 ∧ c p ≠ c (546 - p) := by
  rw [splitLabels, List.mem_toFinset, List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, he⟩, hm⟩
    exact ⟨by omega, by omega, hm⟩
  · rintro ⟨lo, hi, hm⟩
    exact ⟨⟨p - 1, by omega, by omega⟩, hm⟩

theorem split_182 {c : ℕ → Fin κ} (hp : Proper 545 c) : 182 ∈ splitLabels c := by
  refine mem_splitLabels.mpr ⟨by decide, by decide, ?_⟩
  exact fun h => hp 182 182 (by decide) (by decide) (by decide) ⟨rfl, h⟩

/-- Unordered wrapping pairs, including doubles. -/
def modularPairs (c : ℕ → Fin κ) : Finset (ℕ × ℕ) :=
  (Icc 1 545 ×ˢ Icc 1 545).filter fun (x, y) =>
    x ≤ y ∧ 546 < x + y ∧ c x = c y ∧ c y = c (x + y - 546)

@[simp] theorem modularPairs_spec {c : ℕ → Fin κ} {x y : ℕ} :
    (x, y) ∈ modularPairs c ↔ 0 < x ∧ x ≤ y ∧ y ≤ 545 ∧ 546 < x + y ∧
      c x = c y ∧ c x = c (x + y - 546) := by
  simp only [modularPairs, mem_filter, mem_product, mem_Icc, and_assoc]
  constructor
  · rintro ⟨hx, _, _, hy, hle, hw, he, hz⟩
    exact ⟨hx, hle, hy, hw, he, he.trans hz⟩
  · rintro ⟨hx, hle, hy, hw, he, hz⟩
    exact ⟨hx, hle.trans hy, le_trans hx hle, hy, hle, hw, he, he.symm.trans hz⟩

attribute [local irreducible] modularPairs splitLabels

def high (c : ℕ → Fin κ) (p : ℕ) : Fin κ := c (546 - p)

/-- Number of high endpoints of colour i on a specified set of labels. -/
def countHigh (c : ℕ → Fin κ) (S : Finset ℕ) (i : Fin κ) : ℕ :=
  (S.filter fun p => high c p = i).card

/-- Cross-colour products among the colours in A, counting each pair once. -/
def cross (c : ℕ → Fin κ) (S : Finset ℕ) (A : Finset (Fin κ)) : ℕ :=
  ∑ i ∈ A, ∑ k ∈ A, if i < k then countHigh c S i * countHigh c S k else 0

/-- The correction omits all terms involving the chosen largest colour j. -/
def correction (c : ℕ → Fin κ) (j : Fin κ) : ℕ :=
  cross c (splitLabels c) (univ.erase j)

def eligible (c : ℕ → Fin κ) (S : Finset ℕ) (q : ℕ) : Finset ℕ :=
  S.filter fun p => p ≤ q ∧ (high c p = high c q ∨ high c p = c q)

def orderedCount (c : ℕ → Fin κ) (S : Finset ℕ) : ℕ :=
  ∑ q ∈ S, (eligible c S q).card

private theorem split_addend {c : ℕ → Fin κ} (hp : Proper 545 c) {x y : ℕ}
    (hx : x ≤ 545) (hy : y ≤ 545) (hw : 546 < x + y)
    (he : c x = c y) (hz : c y = c (x + y - 546)) :
    c x ≠ high c x := by
  intro h
  apply hp (546 - x) (x + y - 546) (by omega) (by omega) (by omega)
  rw [show 546 - x + (x + y - 546) = y by omega]
  exact ⟨h.symm.trans (he.trans hz), hz.symm⟩

private def slot (a : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨rep 546 a.1, 546 - a.2⟩

private theorem slot_mem {c : ℕ → Fin κ} (hp : Proper 545 c) {a : ℕ × ℕ}
    (ha : a ∈ modularPairs c) :
    slot a ∈ ((splitLabels c).sigma (eligible c (splitLabels c))).erase ⟨182, 182⟩ := by
  obtain ⟨x, y⟩ := a
  obtain ⟨hx, hle, hy, hw, he, hz⟩ :=
    (modularPairs_spec (c := c) (x := x) (y := y)).mp ha
  have hx' := hle.trans hy
  have hxs := split_addend hp hx' hy hw he (he.symm.trans hz)
  have hys := split_addend hp hy hx' (by omega) he.symm (by rw [add_comm y x]; exact hz)
  unfold high at hxs hys
  have hmid : x ≠ 273 := by rintro rfl; exact hxs rfl
  have hyy : 546 - (546 - y) = y := by omega
  have hq : rep 546 x ∈ splitLabels c := by
    apply mem_splitLabels.mpr
    unfold rep
    refine ⟨by omega, by omega, ?_⟩
    rcases le_total x (546 - x) with h | h
    · rwa [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, show 546 - (546 - x) = x by omega]
      exact Ne.symm hxs
  have hpp : 546 - y ∈ splitLabels c := by
    apply mem_splitLabels.mpr
    rw [hyy]
    exact ⟨by omega, by omega, Ne.symm hys⟩
  refine mem_erase.mpr ⟨?_, mem_sigma.mpr ⟨hq, mem_filter.mpr ⟨hpp, ?_⟩⟩⟩
  · intro h
    have h₁ : rep 546 x = 182 := congrArg Sigma.fst h
    have h₂ : 546 - y = 182 := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) h
    unfold rep at h₁
    have ex : x = 364 := by omega
    have ey : y = 364 := by omega
    subst x y
    exact (mem_splitLabels.mp (split_182 hp)).2.2 hz.symm
  · change 546 - y ≤ rep 546 x ∧
      (high c (546 - y) = high c (rep 546 x) ∨ high c (546 - y) = c (rep 546 x))
    unfold high rep
    rw [hyy]
    refine ⟨by omega, ?_⟩
    rcases le_total x (546 - x) with h | h
    · rw [Nat.min_eq_left h]
      exact Or.inr he.symm
    · rw [Nat.min_eq_right h, show 546 - (546 - x) = x by omega]
      exact Or.inl he.symm

private theorem slot_inj {c : ℕ → Fin κ} (hp : Proper 545 c) :
    Set.InjOn slot (modularPairs c : Set (ℕ × ℕ)) := by
  rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv h
  obtain ⟨_, hle, hy, hw, he, hz⟩ :=
    (modularPairs_spec (c := c) (x := x) (y := y)).mp hxy
  obtain ⟨_, hu, hv, _, hu', _⟩ :=
    (modularPairs_spec (c := c) (x := u) (y := v)).mp huv
  have h₁ : rep 546 x = rep 546 u := congrArg Sigma.fst h
  have h₂ : 546 - y = 546 - v := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) h
  have ey : y = v := by omega
  subst v
  have ex : x = u := by
    by_contra hn
    unfold rep at h₁
    have eu : u = 546 - x := by omega
    exact split_addend hp (hle.trans hy) hy hw he (he.symm.trans hz)
      (he.trans (hu'.symm.trans (congrArg c eu)))
  rw [ex]

/-- The bound using all split endpoints in label order. The missing diagonal
is the label 182, whose high endpoint cannot wrap to its own low colour. -/
theorem ordered_bound {c : ℕ → Fin κ} (hp : Proper 545 c) :
    (modularPairs c).card + 1 ≤ orderedCount c (splitLabels c) := by
  let S := splitLabels c
  have hd : (⟨182, 182⟩ : Σ _ : ℕ, ℕ) ∈ S.sigma (eligible c S) :=
    mem_sigma.mpr ⟨split_182 hp, mem_filter.mpr ⟨split_182 hp, le_rfl, Or.inl rfl⟩⟩
  have h := card_le_card_of_injOn (s := modularPairs c)
    (t := (S.sigma (eligible c S)).erase ⟨182, 182⟩) slot
    (fun a ha => slot_mem hp (a := a) ha) (slot_inj hp)
  have hpos := card_pos.mpr ⟨_, hd⟩
  rw [card_erase_of_mem hd] at h
  change (modularPairs c).card + 1 ≤ ∑ q ∈ S, (eligible c S q).card
  rw [← card_sigma]
  omega

private theorem sum_except (c : ℕ → Fin κ) (S : Finset ℕ) (j : Fin κ) :
    ∑ i ∈ univ.erase j, countHigh c S i = S.card - countHigh c S j := by
  have h := sum_erase_add univ (countHigh c S) (mem_univ j)
  have ht : ∑ i, countHigh c S i = S.card := by
    unfold countHigh
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  omega

private theorem cross_erase (c : ℕ → Fin κ) (S : Finset ℕ) (j : Fin κ) :
    cross c S univ = cross c S (univ.erase j) +
      countHigh c S j * (S.card - countHigh c S j) := by
  let f (i k : Fin κ) := if i < k then countHigh c S i * countHigh c S k else 0
  have hj := mem_univ j
  change (∑ i, ∑ k, f i k) = (∑ i ∈ univ.erase j, ∑ k ∈ univ.erase j, f i k) + _
  rw [← sum_erase_add univ (fun i => ∑ k, f i k) hj]
  have hsplit (i : Fin κ) : ∑ k, f i k = (∑ k ∈ univ.erase j, f i k) + f i j :=
    (sum_erase_add univ (f i) hj).symm
  simp_rw [hsplit]
  rw [sum_add_distrib, show f j j = 0 by simp [f], add_zero, add_assoc, ← sum_add_distrib]
  rw [← sum_except c S j, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h | h
  · simp [f, h, not_lt.mpr h.le, Nat.mul_comm]
  · simp [f, h, not_lt.mpr h.le]

private theorem countHigh_le (c : ℕ → Fin κ) (S : Finset ℕ) (i : Fin κ) :
    countHigh c S i ≤ S.card := card_filter_le _ _

private theorem countHigh_insert (c : ℕ → Fin κ) {S : Finset ℕ} {q : ℕ} (hq : q ∉ S)
    (i : Fin κ) :
    countHigh c (insert q S) i = countHigh c S i + if high c q = i then 1 else 0 := by
  unfold countHigh
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hq])]
  · simp

private theorem cross_insert (c : ℕ → Fin κ) {S : Finset ℕ} {q : ℕ} (hq : q ∉ S) :
    cross c (insert q S) univ = cross c S univ + (S.card - countHigh c S (high c q)) := by
  let a := high c q
  have keep (i : Fin κ) (hi : i ∈ univ.erase a) :
      countHigh c (insert q S) i = countHigh c S i := by
    rw [countHigh_insert c hq, ite_eq_right (Ne.symm (mem_erase.mp hi).1), add_zero]
  have hs : cross c (insert q S) (univ.erase a) = cross c S (univ.erase a) := by
    unfold cross
    refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
    rw [keep i hi, keep k hk]
  rw [cross_erase c (insert q S) a, cross_erase c S a, hs, card_insert_of_notMem hq,
    countHigh_insert c hq, ite_eq_left (show high c q = a from rfl),
    Nat.add_sub_add_right, Nat.add_mul, Nat.one_mul, add_assoc]

private theorem ordered_insert (c : ℕ → Fin κ) {S : Finset ℕ} {q : ℕ}
    (hlast : ∀ p ∈ S, p < q) :
    orderedCount c (insert q S) ≤ orderedCount c S + countHigh c S (high c q) +
      countHigh c S (c q) + 1 := by
  have hq : q ∉ S := fun h => lt_irrefl q (hlast q h)
  have keep (p : ℕ) (hp : p ∈ S) :
      eligible c (insert q S) p = eligible c S p := by
    unfold eligible
    rw [filter_insert, ite_eq_right (fun h => (hlast p hp).not_ge h.1)]
  have incl : eligible c (insert q S) q ⊆ insert q
      ((S.filter fun i => high c i = high c q) ∪ (S.filter fun i => high c i = c q)) := by
    intro i hi
    obtain ⟨hmem, _, he⟩ := mem_filter.mp hi
    rcases mem_insert.mp hmem with rfl | hm
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    exact mem_union.mpr (he.imp (fun h => mem_filter.mpr ⟨hm, h⟩)
      (fun h => mem_filter.mpr ⟨hm, h⟩))
  have hn : (eligible c (insert q S) q).card ≤
      countHigh c S (high c q) + countHigh c S (c q) + 1 :=
    (card_le_card incl).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
      (card_union_le _ _) 1))
  have old : ∑ p ∈ S, (eligible c (insert q S) p).card = orderedCount c S :=
    sum_congr rfl (fun p hp => congrArg Finset.card (keep p hp))
  unfold orderedCount at *
  rw [sum_insert hq, old]
  omega

/-- When adding the largest label q, the increase in m(s − m) covers every
earlier high endpoint with the new low colour. The old and new maximizers
may differ. -/
private theorem potential_step (c : ℕ → Fin κ) {S : Finset ℕ} {q : ℕ} (hq : q ∉ S)
    (hne : c q ≠ high c q) (j k : Fin κ)
    (hj : ∀ i, countHigh c S i ≤ countHigh c S j)
    (hk : ∀ i, countHigh c (insert q S) i ≤ countHigh c (insert q S) k) :
    countHigh c S j * (S.card - countHigh c S j) + countHigh c S (c q) ≤
      countHigh c (insert q S) k * ((insert q S).card - countHigh c (insert q S) k) := by
  let a := high c q
  have hbound := countHigh_le c S j
  have hlow := hj (c q)
  have hnew := hk a
  have hold := hk j
  rw [countHigh_insert c hq, ite_eq_left (show high c q = a from rfl)] at hnew
  rw [countHigh_insert c hq] at hold
  have hupper : countHigh c (insert q S) k ≤
      max (countHigh c S j) (countHigh c S a + 1) := by
    rw [countHigh_insert c hq]
    split
    · next he => rw [← he]; exact le_max_right _ _
    · rw [add_zero]; exact le_trans (hj k) (le_max_left _ _)
  rw [card_insert_of_notMem hq]
  by_cases he : countHigh c S a = countHigh c S j
  · have hl : countHigh c S (c q) ≤ S.card - countHigh c S j := by
      rw [← he, ← sum_except c S a]
      exact single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hne, mem_univ _⟩)
    have he' : countHigh c (insert q S) k = countHigh c S j + 1 := by omega
    rw [he', Nat.add_sub_add_right, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hl _
  · have ha := hj a
    have he' : countHigh c (insert q S) k = countHigh c S j := by omega
    rw [he', show S.card + 1 - countHigh c S j = S.card - countHigh c S j + 1 by omega,
      Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left hlow _

private theorem ordered_cross (c : ℕ → Fin κ) (S : Finset ℕ) (hs : S ⊆ splitLabels c)
    (j : Fin κ) (hj : ∀ i, countHigh c S i ≤ countHigh c S j) :
    orderedCount c S + cross c S univ ≤ (S.card + 1).choose 2 +
      countHigh c S j * (S.card - countHigh c S j) := by
  induction S using Finset.induction_on_max generalizing j with
  | empty => simp [orderedCount, cross, countHigh]
  | insert q S hlast ih =>
    have hq : q ∉ S := fun h => lt_irrefl q (hlast q h)
    obtain ⟨k, _, hk⟩ := exists_max_image univ (countHigh c S) ⟨c 1, mem_univ _⟩
    have hmax : ∀ i, countHigh c S i ≤ countHigh c S k := fun i => hk i (mem_univ _)
    have hprev := ih (fun _ h => hs (mem_insert_of_mem h)) k hmax
    have hne := (mem_splitLabels.mp (hs (mem_insert_self q S))).2.2
    have hp := potential_step c hq hne k j hmax hj
    have hstep := ordered_insert c hlast
    have hv := countHigh_le c S (high c q)
    have ht : ((insert q S).card + 1).choose 2 =
        S.card + 1 + (S.card + 1).choose 2 := by
      rw [card_insert_of_notMem hq]
      exact (Nat.choose_succ_succ (S.card + 1) 1).trans (by rw [Nat.choose_one_right])
    rw [ht, cross_insert c hq]
    omega

/-- The additive form avoids any truncation in natural subtraction. The
chosen colour j can be any maximizer, including in a tie. -/
theorem high_count_bound_add {c : ℕ → Fin κ} (hp : Proper 545 c) (j : Fin κ)
    (hj : ∀ i, countHigh c (splitLabels c) i ≤ countHigh c (splitLabels c) j) :
    (modularPairs c).card + 1 + correction c j ≤
      (splitLabels c).card * ((splitLabels c).card + 1) / 2 := by
  have h := ordered_cross c (splitLabels c) Subset.rfl j hj
  rw [cross_erase c (splitLabels c) j, Nat.choose_two_right,
    Nat.add_sub_cancel, Nat.mul_comm ((splitLabels c).card + 1)] at h
  have ho := ordered_bound hp
  unfold correction
  omega

/-- At least one diagonal and the cross-colour correction are absent from
the total number of unordered pairs of split labels, allowing repetitions. -/
theorem high_count_bound {c : ℕ → Fin κ} (hp : Proper 545 c) (j : Fin κ)
    (hj : ∀ i, countHigh c (splitLabels c) i ≤ countHigh c (splitLabels c) j) :
    (modularPairs c).card ≤ (splitLabels c).card * ((splitLabels c).card + 1) / 2 -
      1 - correction c j := by
  have h := high_count_bound_add hp j hj
  omega

private theorem correction_pos {c : ℕ → Fin κ} {j i k : Fin κ}
    (hi : i ∈ ((splitLabels c).image (high c)).erase j)
    (hk : k ∈ ((splitLabels c).image (high c)).erase j)
    (hlt : i < k) : 0 < correction c j := by
  have pos (a : Fin κ) (ha : a ∈ ((splitLabels c).image (high c)).erase j) :
      0 < countHigh c (splitLabels c) a := by
    obtain ⟨p, hp, he⟩ := mem_image.mp (mem_erase.mp ha).2
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, he⟩⟩
  have hi' : i ∈ univ.erase j := mem_erase.mpr ⟨(mem_erase.mp hi).1, mem_univ _⟩
  have hk' : k ∈ univ.erase j := mem_erase.mpr ⟨(mem_erase.mp hk).1, mem_univ _⟩
  unfold correction cross
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hi')
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hk')
  rw [ite_eq_left hlt]
  exact Nat.mul_pos (pos i hi) (pos k hk)

/-- Attainment of the quadratic bound permits at most two colours on the
high endpoints of split pairs. -/
theorem at_most_two_of_equality {c : ℕ → Fin κ} (hp : Proper 545 c)
    (he : (modularPairs c).card =
      (splitLabels c).card * ((splitLabels c).card + 1) / 2 - 1) :
    ((splitLabels c).image (high c)).card ≤ 2 := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ (countHigh c (splitLabels c)) ⟨c 1, mem_univ _⟩
  have hb := high_count_bound_add hp j (fun i => hj i (mem_univ _))
  have hzero : correction c j = 0 := by omega
  have hsmall : (((splitLabels c).image (high c)).erase j).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · exact False.elim ((correction_pos hi hk hlt).ne' hzero)
    · rfl
    · exact False.elim ((correction_pos hk hi hgt).ne' hzero)
  have hpred := pred_card_le_card_erase (s := (splitLabels c).image (high c)) (a := j)
  omega

end General

/-! ## Specialization to the six-colour split and pair definitions -/

open TerminalSaturation546 ModularSplitBound545

abbrev high (c : Word) (p : ℕ) : Fin 6 := General.high c p

abbrev countHigh (c : Word) (S : Finset ℕ) (i : Fin 6) : ℕ := General.countHigh c S i

abbrev cross (c : Word) (S : Finset ℕ) (A : Finset (Fin 6)) : ℕ := General.cross c S A

abbrev correction (c : Word) (j : Fin 6) : ℕ := General.correction c j

abbrev eligible (c : Word) (S : Finset ℕ) (q : ℕ) : Finset ℕ := General.eligible c S q

abbrev orderedCount (c : Word) (S : Finset ℕ) : ℕ := General.orderedCount c S

theorem splitLabels_six (c : Word) : General.splitLabels c = splitLabels c := rfl

theorem modularPairs_six (c : Word) : General.modularPairs c = modularPairs c := rfl

theorem ordered_bound {c : Word} (hp : Proper 545 c) :
    (modularPairs c).card + 1 ≤ orderedCount c (splitLabels c) :=
  General.ordered_bound hp

theorem high_count_bound_add {c : Word} (hp : Proper 545 c) (j : Fin 6)
    (hj : ∀ i, countHigh c (splitLabels c) i ≤ countHigh c (splitLabels c) j) :
    (modularPairs c).card + 1 + correction c j ≤
      (splitLabels c).card * ((splitLabels c).card + 1) / 2 :=
  General.high_count_bound_add hp j hj

theorem high_count_bound {c : Word} (hp : Proper 545 c) (j : Fin 6)
    (hj : ∀ i, countHigh c (splitLabels c) i ≤ countHigh c (splitLabels c) j) :
    (modularPairs c).card ≤ (splitLabels c).card * ((splitLabels c).card + 1) / 2 -
      1 - correction c j :=
  General.high_count_bound hp j hj

theorem at_most_two_of_equality {c : Word} (hp : Proper 545 c)
    (he : (modularPairs c).card =
      (splitLabels c).card * ((splitLabels c).card + 1) / 2 - 1) :
    ((splitLabels c).image (high c)).card ≤ 2 :=
  General.at_most_two_of_equality hp he

end ClassicalSchur.ModularHighCount545
