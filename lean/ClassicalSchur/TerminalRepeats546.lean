/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib

/-!
# Close pairs in a set of integers force repeated sums

A repeated difference gives two representations of one sum. For an increasing
sequence confined to known intervals, the differences at small rank distance
have a bounded total, so many of them coincide. This is the one-block case of
`research/obstruction-closure-matrix/small-certificate/README.md`.
-/

namespace ClassicalSchur.TerminalRepeats546
open Finset

/-- Unordered pairs, doubles included. -/
def lePairs (T : Finset ℕ) : Finset (ℕ × ℕ) := (T ×ˢ T).filter fun p => p.1 ≤ p.2

def ltPairs (T : Finset ℕ) : Finset (ℕ × ℕ) := (T ×ˢ T).filter fun p => p.1 < p.2

def rep (T : Finset ℕ) (z : ℕ) : ℕ := ((lePairs T).filter fun p => p.1 + p.2 = z).card

/-- Sum occurrences beyond the first at each destination. -/
def excess (T : Finset ℕ) : ℕ :=
  ∑ z ∈ (lePairs T).image (fun p => p.1 + p.2), (rep T z - 1)

private theorem half {ι : Type*} [DecidableEq ι] (F : Finset ι) (g : ι → ℕ)
    (hg : ∀ p ∈ F, ∀ q ∈ F, g p = g q → p = q) :
    2 * ((F ×ˢ F).filter fun p => g p.1 < g p.2).card + F.card = F.card * F.card := by
  have h1 : ((F ×ˢ F).filter fun p => g p.2 < g p.1).card =
      ((F ×ˢ F).filter fun p => g p.1 < g p.2).card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      tauto
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
    · rintro ⟨a, b⟩ hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [mem_filter, mem_product] at hp ⊢
      tauto
  have h2 : ((F ×ˢ F).filter fun p => p.1 = p.2).card = F.card := by
    refine (card_bij (fun p _ => (p, p)) ?_ ?_ ?_).symm
    · intro p hp
      simp [hp]
    · intro p _ q _ h
      exact (Prod.mk.inj h).1
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product] at hp
      exact ⟨a, hp.1.1, by simp [hp.2]⟩
  have h3 := card_filter_add_card_filter_not (s := F ×ˢ F) (fun p => g p.1 < g p.2)
  have h4 := card_filter_add_card_filter_not
    (s := (F ×ˢ F).filter fun p => ¬ g p.1 < g p.2) (fun p => g p.2 < g p.1)
  have e1 : ((F ×ˢ F).filter fun p => ¬ g p.1 < g p.2).filter (fun p => g p.2 < g p.1) =
      (F ×ˢ F).filter fun p => g p.2 < g p.1 := by
    ext p
    simp only [mem_filter]
    constructor
    · tauto
    · rintro ⟨h, k⟩
      exact ⟨⟨h, by omega⟩, k⟩
  have e2 : ((F ×ˢ F).filter fun p => ¬ g p.1 < g p.2).filter (fun p => ¬ g p.2 < g p.1) =
      (F ×ˢ F).filter fun p => p.1 = p.2 := by
    ext p
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨h, k⟩, l⟩
      exact ⟨h, hg _ h.1 _ h.2 (by omega)⟩
    · rintro ⟨h, k⟩
      rw [k] at h ⊢
      simp [h]
  rw [e1, e2, h1, h2] at h4
  rw [card_product] at h3
  omega

private def crossD (T : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (ltPairs T ×ˢ ltPairs T).filter fun q => q.1.2 - q.1.1 = q.2.2 - q.2.1 ∧ q.1.1 < q.2.1

private def crossS (T : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (lePairs T ×ˢ lePairs T).filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ q.1.1 < q.2.1

private theorem cross (T : Finset ℕ) : (crossD T).card ≤ 2 * (crossS T).card := by
  have h : (crossD T).card ≤ (crossS T ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn
      (fun q => (((q.1.1, q.2.2), (min q.1.2 q.2.1, max q.1.2 q.2.1)),
        decide (q.1.2 ≤ q.2.1))) ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ h
      simp only [crossD, crossS, ltPairs, lePairs, coe_filter, mem_filter, mem_product,
        Set.mem_ofPred_eq, coe_product, Set.mem_prod, mem_coe, mem_univ, and_true] at h ⊢
      obtain ⟨⟨⟨⟨ha, hb⟩, hab⟩, ⟨hc, he⟩, hce⟩, hd, hac⟩ := h
      rcases le_total b c with hbc | hbc
      · rw [min_eq_left hbc, max_eq_right hbc]
        exact ⟨⟨⟨⟨ha, he⟩, by omega⟩, ⟨hb, hc⟩, by omega⟩, by omega, by omega⟩
      · rw [min_eq_right hbc, max_eq_left hbc]
        exact ⟨⟨⟨⟨ha, he⟩, by omega⟩, ⟨hc, hb⟩, by omega⟩, by omega, by omega⟩
    · rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ _ ⟨⟨a', b'⟩, ⟨c', e'⟩⟩ _ h
      simp only [Prod.mk.injEq, decide_eq_decide] at h ⊢
      omega
  rw [card_product, card_univ, Fintype.card_bool] at h
  omega

private theorem fibD (T : Finset ℕ) :
    (ltPairs T).card ≤ ((ltPairs T).image fun p => p.2 - p.1).card + (crossD T).card := by
  have h1 := card_eq_sum_card_image (fun p : ℕ × ℕ => p.2 - p.1) (ltPairs T)
  have h2 : (crossD T).card = ∑ d ∈ (ltPairs T).image fun p => p.2 - p.1,
      ((crossD T).filter fun q => q.1.2 - q.1.1 = d).card := by
    refine card_eq_sum_card_fiberwise fun q hq => ?_
    have hq' := (mem_product.mp (mem_filter.mp (mem_coe.mp hq)).1).1
    exact mem_coe.mpr (mem_image_of_mem (fun p : ℕ × ℕ => p.2 - p.1) hq')
  rw [h2]
  conv_lhs => rw [h1]
  rw [card_eq_sum_ones, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  have h3 := half ((ltPairs T).filter fun p => p.2 - p.1 = d) (fun p => p.1) (by
    rintro ⟨a, b⟩ h ⟨c, e⟩ k hac
    simp only [ltPairs, mem_filter, mem_product, Prod.mk.injEq] at h k hac ⊢
    omega)
  have h4 : ((((ltPairs T).filter fun p => p.2 - p.1 = d) ×ˢ
      ((ltPairs T).filter fun p => p.2 - p.1 = d)).filter fun p => p.1.1 < p.2.1) =
      (crossD T).filter fun q => q.1.2 - q.1.1 = d := by
    ext q
    simp only [crossD, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h, k⟩, l, n⟩, o⟩
      exact ⟨⟨⟨h, l⟩, by omega, o⟩, k⟩
    · rintro ⟨⟨⟨h, l⟩, k, o⟩, n⟩
      exact ⟨⟨⟨h, n⟩, l, by omega⟩, o⟩
  rw [h4] at h3
  set n := ((ltPairs T).filter fun p => p.2 - p.1 = d).card
  by_contra hc
  have : n * n ≤ 2 * (n - 2) + n := by omega
  obtain ⟨u, hu⟩ : ∃ u, n = u + 2 := ⟨n - 2, by omega⟩
  rw [hu] at this
  have e : u + 2 - 2 = u := by omega
  rw [e] at this
  nlinarith

private theorem fibS (T : Finset ℕ) :
    2 * (crossS T).card ≤ excess T * (excess T + 1) := by
  have h2 : (crossS T).card = ∑ z ∈ (lePairs T).image fun p => p.1 + p.2,
      ((crossS T).filter fun q => q.1.1 + q.1.2 = z).card := by
    refine card_eq_sum_card_fiberwise fun q hq => ?_
    have hq' := (mem_product.mp (mem_filter.mp (mem_coe.mp hq)).1).1
    exact mem_coe.mpr (mem_image_of_mem (fun p : ℕ × ℕ => p.1 + p.2) hq')
  have h3 (z : ℕ) : 2 * ((crossS T).filter fun q => q.1.1 + q.1.2 = z).card =
      (rep T z - 1) ^ 2 + (rep T z - 1) := by
    have h3 := half ((lePairs T).filter fun p => p.1 + p.2 = z) (fun p => p.1) (by
      rintro ⟨a, b⟩ h ⟨c, e⟩ k hac
      simp only [mem_filter, Prod.mk.injEq] at h k hac ⊢
      omega)
    have h4 : ((((lePairs T).filter fun p => p.1 + p.2 = z) ×ˢ
        ((lePairs T).filter fun p => p.1 + p.2 = z)).filter fun p => p.1.1 < p.2.1) =
        (crossS T).filter fun q => q.1.1 + q.1.2 = z := by
      ext q
      simp only [crossS, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h, k⟩, l, n⟩, o⟩
        exact ⟨⟨⟨h, l⟩, by omega, o⟩, k⟩
      · rintro ⟨⟨⟨h, l⟩, k, o⟩, n⟩
        exact ⟨⟨⟨h, n⟩, l, by omega⟩, o⟩
    rw [h4] at h3
    change _ + rep T z = rep T z * rep T z at h3
    rcases Nat.eq_zero_or_pos (rep T z) with h | h
    · rw [h] at h3 ⊢
      simpa using h3
    · obtain ⟨u, hu⟩ : ∃ u, rep T z = u + 1 := ⟨rep T z - 1, by omega⟩
      rw [hu] at h3 ⊢
      rw [Nat.add_sub_cancel]
      nlinarith
  rw [h2, mul_sum, sum_congr rfl fun z _ => h3 z, sum_add_distrib]
  have := sum_sq_le_sq_sum_of_nonneg
    (s := (lePairs T).image fun p => p.1 + p.2) (f := fun z => rep T z - 1)
    fun _ _ => Nat.zero_le _
  change _ ≤ (excess T) ^ 2 at this
  change _ + excess T ≤ _
  nlinarith

/-- Any collection of pairs has few coincident differences unless sums repeat. -/
theorem pairs_le (T : Finset ℕ) (Q : Finset (ℕ × ℕ)) (hQ : Q ⊆ ltPairs T) :
    Q.card ≤ (Q.image fun p => p.2 - p.1).card + excess T * (excess T + 1) := by
  have h1 := fibD T
  have h2 := cross T
  have h3 := fibS T
  have h4 : ((ltPairs T).image fun p => p.2 - p.1).card ≤
      (Q.image fun p => p.2 - p.1).card + (ltPairs T \ Q).card := by
    conv_lhs => rw [← union_sdiff_of_subset hQ, image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have h5 := card_sdiff_add_card_eq_card hQ
  omega

private theorem range_le (S : Finset ℕ) : ∑ i ∈ range S.card, i ≤ ∑ d ∈ S, d := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl _ (ha a h)
    rw [card_insert_of_notMem hn, sum_range_succ, sum_insert hn]
    have : s.card ≤ a := by
      simpa using card_le_card (show s ⊆ range a from fun x hx => mem_range.mpr (ha x hx))
    omega

/-- Many distinct positive values have a large total. -/
theorem total {ι : Type*} [DecidableEq ι] (Q : Finset ι) (g : ι → ℕ)
    (hg : ∀ p ∈ Q, 1 ≤ g p) :
    (∑ i ∈ range (Q.image g).card, i) + Q.card ≤ ∑ p ∈ Q, g p := by
  have h1 : ∑ p ∈ Q, g p = ∑ p ∈ Q, (g p - 1) + Q.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun p hp => by have := hg p hp; omega
  rw [h1]
  refine Nat.add_le_add_right ?_ _
  have h2 : ∑ d ∈ Q.image g, (d - 1) ≤ ∑ p ∈ Q, (g p - 1) := by
    have h := sum_fiberwise_of_maps_to (s := Q) (t := Q.image g) (g := g)
      (fun p hp => mem_image_of_mem g hp) (fun p => g p - 1)
    rw [← h]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    exact single_le_sum (f := fun p => g p - 1) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hp, rfl⟩)
  refine le_trans ?_ h2
  have inj : Set.InjOn (fun d => d - 1) (Q.image g : Set ℕ) := by
    intro a ha b hb h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_coe.mp hb)
    have := hg p hp
    have := hg q hq
    dsimp only at h
    omega
  have h3 := range_le ((Q.image g).image fun d => d - 1)
  rwa [card_image_of_injOn inj, sum_image inj] at h3

private theorem telescope (x a b : ℕ → ℕ) (m l : ℕ) (hl : l < m)
    (hx : ∀ i j, i ≤ j → j < m → x i ≤ x j)
    (ha : ∀ t < m, a t ≤ x t) (hb : ∀ t < m, x t ≤ b t) :
    ∑ h ∈ range (m - l), (x (h + l) - x h) ≤
      ∑ t ∈ range (min l (m - l)), (b (m - 1 - t) - a t) := by
  have key : ∑ h ∈ range (m - l), (x (h + l) - x h) =
      ∑ t ∈ range (min l (m - l)), (x (m - 1 - t) - x t) := by
    zify
    have c1 : ∑ h ∈ range (m - l), ((x (h + l) - x h : ℕ) : ℤ) =
        ∑ h ∈ range (m - l), (x (h + l) : ℤ) - ∑ h ∈ range (m - l), (x h : ℤ) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun h hh => ?_
      have := mem_range.mp hh
      rw [Nat.cast_sub (hx _ _ (by omega) (by omega))]
    have c2 : ∑ t ∈ range (min l (m - l)), ((x (m - 1 - t) - x t : ℕ) : ℤ) =
        ∑ t ∈ range (min l (m - l)), (x (m - 1 - t) : ℤ) -
          ∑ t ∈ range (min l (m - l)), (x t : ℤ) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.mp ht
      rw [Nat.cast_sub (hx _ _ (by omega) (by omega))]
    rw [c1, c2]
    rcases le_total (m - l) l with h | h
    · rw [min_eq_right h, ← sum_range_reflect (fun h => (x (h + l) : ℤ))]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.mp ht
      congr 2
      omega
    · rw [min_eq_left h, ← sum_range_reflect (fun t => (x (m - 1 - t) : ℤ))]
      have e1 := sum_range_add (fun i => (x i : ℤ)) l (m - l)
      have e2 := sum_range_add (fun i => (x i : ℤ)) (m - l) l
      rw [show l + (m - l) = m by omega] at e1
      rw [show m - l + l = m by omega] at e2
      have e3 : ∑ h ∈ range (m - l), (x (h + l) : ℤ) =
          ∑ h ∈ range (m - l), (x (l + h) : ℤ) :=
        sum_congr rfl fun h _ => by rw [add_comm]
      have e4 : ∑ t ∈ range l, (x (m - 1 - (l - 1 - t)) : ℤ) =
          ∑ t ∈ range l, (x (m - l + t) : ℤ) := by
        refine sum_congr rfl fun t ht => ?_
        have := mem_range.mp ht
        congr 2
        omega
      rw [e3, e4]
      linarith
  rw [key]
  refine sum_le_sum fun t ht => ?_
  have := mem_range.mp ht
  have := ha t (by omega)
  have := hb (m - 1 - t) (by omega)
  omega

/-- Upper bound on the total of all differences at rank distance at most `r`. -/
def span (a b : ℕ → ℕ) (m r : ℕ) : ℕ :=
  ∑ l ∈ Icc 1 r, ∑ t ∈ range (min l (m - l)), (b (m - 1 - t) - a t)

/-- The number of index pairs at distance at most `r`. -/
def close (m r : ℕ) : ℕ := ∑ l ∈ Icc 1 r, (m - l)

/-- An increasing sequence in prescribed intervals has at least `s` repeated
sum occurrences, once the displayed arithmetic test holds. -/
theorem le_excess (T : Finset ℕ) (x a b : ℕ → ℕ) (m r s : ℕ) (hr : r < m)
    (hx : ∀ i j, i < j → j < m → x i < x j) (hT : ∀ i < m, x i ∈ T)
    (ha : ∀ t < m, a t ≤ x t) (hb : ∀ t < m, x t ≤ b t)
    (test : span a b m r <
      (∑ i ∈ range (close m r - s * (s - 1)), i) + close m r) :
    s ≤ excess T := by
  classical
  by_contra hc
  let J := (Icc 1 r).sigma fun l => range (m - l)
  let g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (x p.2, x (p.2 + p.1))
  have xinj {i j : ℕ} (hi : i < m) (hj : j < m) (h : x i = x j) : i = j := by
    rcases lt_trichotomy i j with k | k | k
    · have := hx i j k hj; omega
    · exact k
    · have := hx j i k hi; omega
  have memJ {p : Σ _ : ℕ, ℕ} (hp : p ∈ J) : 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 + p.1 < m := by
    have h := mem_sigma.mp hp
    have h1 := mem_Icc.mp h.1
    have h2 := mem_range.mp h.2
    omega
  have ginj : Set.InjOn g (J : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨l, h⟩ hp ⟨l', h'⟩ hq e
    have mp := memJ (mem_coe.mp hp)
    have mq := memJ (mem_coe.mp hq)
    simp only [g, Prod.mk.injEq] at e mp mq
    have e1 := xinj (by omega) (by omega) e.1
    have e2 := xinj (by omega) (by omega) e.2
    subst e1
    have : l = l' := by omega
    subst this
    rfl
  have hQ : J.image g ⊆ ltPairs T := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have mp := memJ hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hT _ (by omega), hT _ (by omega)⟩,
      hx _ _ (by omega) (by omega)⟩
  have h1 := pairs_le T _ hQ
  have h2 := total (J.image g) (fun p => p.2 - p.1) (by
    intro p hp
    have := (mem_filter.mp (hQ hp)).2
    omega)
  have hcard : (J.image g).card = close m r := by
    rw [card_image_of_injOn ginj, card_sigma]
    simp [close]
  have hsum : ∑ p ∈ J.image g, (p.2 - p.1) ≤ span a b m r := by
    rw [sum_image ginj, sum_sigma]
    refine sum_le_sum fun l hl => ?_
    have := mem_Icc.mp hl
    refine telescope x a b m l (by omega) ?_ ha hb
    intro i j hij hj
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact (hx i j h hj).le
  rw [hcard] at h1 h2
  have h3 : excess T * (excess T + 1) ≤ s * (s - 1) := by
    rw [mul_comm s]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h4 : ∑ i ∈ range (close m r - s * (s - 1)), i ≤
      ∑ i ∈ range ((J.image g).image fun p => p.2 - p.1).card, i :=
    sum_le_sum_of_subset (range_mono (by omega))
  omega

end ClassicalSchur.TerminalRepeats546
