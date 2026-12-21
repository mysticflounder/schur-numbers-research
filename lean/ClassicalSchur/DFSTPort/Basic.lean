/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib

/-!
# Sums of two finite sets of non-negative integers: counting tools

Tools for Freiman's theorems on the cardinality of `M + N`, for finite sets `M`, `N` of
non-negative integers (G. A. Freiman, Izv. Vyssh. Uchebn. Zaved. Mat. 3(28) (1962); the
proofs follow J. Steinig, *On Freiman's theorems concerning the sum of two finite sets of
integers*, Astérisque 258 (1999), 129–140).

## Main definitions

* `countLe M s`, `countGe M s`: the number of elements of `M` that are `≤ s`, resp. `≥ s`.
* `top M t`: the part of `M` at and above `t`, translated down by `t`.
* `reflect M b`: the set `{b - x : x ∈ M}`.
* `posDiffs A`: the set of positive differences `x - y` of elements of `A`.

## Main results

* `card_add_card_le_card_add_add_one`: `|M| + |N| ≤ |M + N| + 1`.
* `mem_add_of_countLe`: if `M` and `N` together have at least `s + 2` elements in `[0, s]`,
  then `s ∈ M + N` (Steinig, Theorem 2.1).
* `card_add_card_le_of_separated`: two subsets of a set, one below `v` and one above `u`,
  overlap in at most `v + 1 - u` elements.
* `card_add_two_mul_card_le`: if `Y` lies in one residue class modulo `d` and `X` does not,
  then `|X| + 2|Y| ≤ |X + Y| + 2` (Steinig, Proposition 2.2, for residue classes).
-/

open Finset
open scoped Pointwise

namespace ClassicalSchur.Freiman

variable {M N : Finset ℕ} {b c s t x : ℕ}

/-! ### Counting functions -/

/-- `countLe M s` is the number of elements of `M` that are at most `s`. -/
def countLe (M : Finset ℕ) (s : ℕ) : ℕ := (M.filter fun x => x ≤ s).card

/-- `countGe M s` is the number of elements of `M` that are at least `s`. -/
def countGe (M : Finset ℕ) (s : ℕ) : ℕ := (M.filter fun x => s ≤ x).card

theorem countLe_mono (M : Finset ℕ) (h : s ≤ t) : countLe M s ≤ countLe M t :=
  card_le_card fun x hx => by
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩

theorem countLe_le_card (M : Finset ℕ) (s : ℕ) : countLe M s ≤ M.card :=
  card_le_card (filter_subset _ _)

theorem countLe_eq_card (h : ∀ x ∈ M, x ≤ s) : countLe M s = M.card := by
  unfold countLe
  rw [filter_true_of_mem h]

theorem countLe_le_succ (M : Finset ℕ) (s : ℕ) : countLe M s ≤ s + 1 := by
  have h : (M.filter fun x => x ≤ s) ⊆ range (s + 1) := fun x hx => by
    simp only [mem_filter] at hx
    exact mem_range.mpr (by omega)
  have h2 := card_le_card h
  rw [card_range] at h2
  exact h2

theorem countLe_succ (M : Finset ℕ) (s : ℕ) :
    countLe M (s + 1) = countLe M s + if s + 1 ∈ M then 1 else 0 := by
  unfold countLe
  by_cases hmem : s + 1 ∈ M
  · simp only [hmem, ↓reduceIte]
    have h : (M.filter fun x => x ≤ s + 1) = insert (s + 1) (M.filter fun x => x ≤ s) := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx, hle⟩
        by_cases hxs : x = s + 1
        · exact Or.inl hxs
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx, hle⟩)
        · exact ⟨hmem, le_rfl⟩
        · exact ⟨hx, by omega⟩
    rw [h, card_insert_of_notMem]
    simp
  · simp only [hmem, ↓reduceIte, add_zero]
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hle⟩
      refine ⟨hx, ?_⟩
      by_contra hlt
      have hxs : x = s + 1 := by omega
      exact hmem (hxs ▸ hx)
    · rintro ⟨hx, hle⟩
      exact ⟨hx, by omega⟩

/-- `countLe M` grows by at most one per step. -/
theorem countLe_succ_le (M : Finset ℕ) (s : ℕ) : countLe M (s + 1) ≤ countLe M s + 1 := by
  rw [countLe_succ]
  split_ifs <;> omega

theorem mem_of_countLe_lt (h : countLe M s < countLe M (s + 1)) : s + 1 ∈ M := by
  by_contra hmem
  rw [countLe_succ] at h
  simp only [hmem, ↓reduceIte] at h
  omega

theorem countLe_succ_of_mem (h : s + 1 ∈ M) : countLe M (s + 1) = countLe M s + 1 := by
  rw [countLe_succ]
  simp only [h, ↓reduceIte]

theorem countLe_succ_of_notMem (h : s + 1 ∉ M) : countLe M (s + 1) = countLe M s := by
  rw [countLe_succ]
  simp only [h, ↓reduceIte, add_zero]

theorem countLe_zero (h : 0 ∈ M) : countLe M 0 = 1 := by
  unfold countLe
  have : (M.filter fun x => x ≤ 0) = {0} := by
    ext x
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, hx⟩
      omega
    · rintro rfl
      exact ⟨h, le_rfl⟩
  rw [this, card_singleton]

theorem countLe_add_countGe (M : Finset ℕ) (t : ℕ) :
    countLe M t + countGe M t = M.card + if t ∈ M then 1 else 0 := by
  unfold countLe countGe
  have hU : (M.filter fun x => x ≤ t) ∪ (M.filter fun x => t ≤ x) = M := by
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases le_total x t with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hI : ((M.filter fun x => x ≤ t) ∩ (M.filter fun x => t ≤ x)).card =
      if t ∈ M then 1 else 0 := by
    split_ifs with ht
    · have : (M.filter fun x => x ≤ t) ∩ (M.filter fun x => t ≤ x) = {t} := by
        ext x
        simp only [mem_inter, mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
          omega
        · rintro rfl
          exact ⟨⟨ht, le_rfl⟩, ⟨ht, le_rfl⟩⟩
      rw [this, card_singleton]
    · rw [card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro x hx
      simp only [mem_inter, mem_filter] at hx
      obtain ⟨⟨hxM, h1⟩, ⟨-, h2⟩⟩ := hx
      have hxt : x = t := by omega
      exact ht (hxt ▸ hxM)
  have h := card_union_add_card_inter (M.filter fun x => x ≤ t) (M.filter fun x => t ≤ x)
  rw [hU, hI] at h
  omega

theorem countLe_add_countGe_of_mem (h : t ∈ M) : countLe M t + countGe M t = M.card + 1 := by
  rw [countLe_add_countGe]
  simp only [h, ↓reduceIte]

/-- The elements above `s` are the elements at or above `s + 1`. -/
theorem countLe_add_countGe_succ (M : Finset ℕ) (s : ℕ) :
    countLe M s + countGe M (s + 1) = M.card := by
  unfold countLe countGe
  have hU : (M.filter fun x => x ≤ s) ∪ (M.filter fun x => s + 1 ≤ x) = M := by
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases Nat.lt_or_ge s x with h' | h'
      · exact Or.inr ⟨h, h'⟩
      · exact Or.inl ⟨h, h'⟩
  have hD : Disjoint (M.filter fun x => x ≤ s) (M.filter fun x => s + 1 ≤ x) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_filter] at hx hx'
    omega
  have h := card_union_of_disjoint hD
  rw [hU] at h
  omega

/-! ### Elementary bounds for sumsets -/

/-- `|M| + |N| - 1 ≤ |M + N|` for nonempty finite sets of naturals. -/
theorem card_add_card_le_card_add_add_one (hM : M.Nonempty) (hN : N.Nonempty) :
    M.card + N.card ≤ (M + N).card + 1 := by
  obtain ⟨a, ha, hamin⟩ : ∃ a ∈ N, ∀ y ∈ N, a ≤ y :=
    ⟨N.min' hN, N.min'_mem hN, fun y hy => N.min'_le y hy⟩
  obtain ⟨b, hb, hbmax⟩ : ∃ b ∈ M, ∀ x ∈ M, x ≤ b :=
    ⟨M.max' hM, M.max'_mem hM, fun x hx => M.le_max' x hx⟩
  have hX : (M.image fun x => x + a).card = M.card :=
    card_image_of_injective _ fun x y h => by simpa using h
  have hY : (N.image fun y => b + y).card = N.card :=
    card_image_of_injective _ fun x y h => by simpa using h
  have hsub : (M.image fun x => x + a) ∪ (N.image fun y => b + y) ⊆ M + N := by
    intro z hz
    simp only [mem_union, mem_image] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact add_mem_add hx ha
    · exact add_mem_add hb hy
  have hinter : ((M.image fun x => x + a) ∩ (N.image fun y => b + y)).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    simp only [mem_inter, mem_image] at hz hw
    obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩ := hz
    obtain ⟨⟨x', hx', rfl⟩, ⟨y', hy', hxy'⟩⟩ := hw
    have := hbmax x hx
    have := hbmax x' hx'
    have := hamin y hy
    have := hamin y' hy'
    omega
  have h1 := card_union_add_card_inter (M.image fun x => x + a) (N.image fun y => b + y)
  have h2 := card_le_card hsub
  omega

/-- **Steinig, Theorem 2.1.** If `M` and `N` together have at least `s + 2` elements in
`[0, s]`, then `s ∈ M + N`. -/
theorem mem_add_of_countLe (h : s + 2 ≤ countLe M s + countLe N s) : s ∈ M + N := by
  by_contra hs
  have hYcard : ((N.filter fun y => y ≤ s).image fun y => s - y).card = countLe N s := by
    apply card_image_of_injOn
    intro y hy y' hy' hyy
    rw [mem_coe, mem_filter] at hy hy'
    have hyy' : s - y = s - y' := hyy
    omega
  have hdisj : Disjoint (M.filter fun x => x ≤ s)
      ((N.filter fun y => y ≤ s).image fun y => s - y) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [mem_filter, mem_image] at hx hy
    obtain ⟨y, ⟨hyN, hys⟩, rfl⟩ := hy
    apply hs
    rw [mem_add]
    exact ⟨s - y, hx.1, y, hyN, by omega⟩
  have hsub : (M.filter fun x => x ≤ s) ∪ ((N.filter fun y => y ≤ s).image fun y => s - y) ⊆
      range (s + 1) := by
    intro x hx
    simp only [mem_union, mem_filter, mem_image, mem_range] at hx ⊢
    rcases hx with ⟨-, h⟩ | ⟨y, -, rfl⟩ <;> omega
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_range, hYcard] at h1
  have h2 : (M.filter fun x => x ≤ s).card = countLe M s := rfl
  omega

/-- Two subsets `E₁`, `E₂` of `S` with `E₁` at or below `v` and `E₂` at or above `u` overlap in
at most `v + 1 - u` elements. -/
theorem card_add_card_le_of_separated {S E₁ E₂ : Finset ℕ} {u v : ℕ} (h₁ : E₁ ⊆ S)
    (h₂ : E₂ ⊆ S) (hv : ∀ x ∈ E₁, x ≤ v) (hu : ∀ x ∈ E₂, u ≤ x) :
    E₁.card + E₂.card ≤ S.card + (v + 1 - u) := by
  have hint : (E₁ ∩ E₂).card ≤ v + 1 - u := by
    calc (E₁ ∩ E₂).card ≤ (Icc u v).card := card_le_card fun x hx => by
          rw [mem_inter] at hx
          exact mem_Icc.mpr ⟨hu x hx.2, hv x hx.1⟩
      _ = v + 1 - u := Nat.card_Icc u v
  have h1 := card_union_add_card_inter E₁ E₂
  have h2 := card_le_card (union_subset h₁ h₂)
  omega

/-- Two disjoint subsets of `S` have at most `|S|` elements in total. -/
theorem card_add_card_le_of_disjoint {S E₁ E₂ : Finset ℕ} (h₁ : E₁ ⊆ S) (h₂ : E₂ ⊆ S)
    (h : ∀ x ∈ E₁, x ∉ E₂) : E₁.card + E₂.card ≤ S.card := by
  have hD : Disjoint E₁ E₂ := disjoint_left.mpr h
  have h1 := card_union_of_disjoint hD
  have h2 := card_le_card (union_subset h₁ h₂)
  omega

/-- **Steinig, Proposition 2.2** (for residue classes). If `Y` lies in one residue class
modulo `d` and `X` has two elements in different classes, then
`|X| + 2|Y| ≤ |X + Y| + 2`. -/
theorem card_add_two_mul_card_le {X Y : Finset ℕ} {d x₀ x₁ : ℕ} (hY : Y.Nonempty)
    (hYd : ∀ y ∈ Y, ∀ y' ∈ Y, y % d = y' % d) (hx₀ : x₀ ∈ X) (hx₁ : x₁ ∈ X)
    (hne : x₀ % d ≠ x₁ % d) : X.card + 2 * Y.card ≤ (X + Y).card + 2 := by
  have hsplit := card_filter_add_card_filter_not (s := X) (fun x => x % d = x₀ % d)
  have h0 : (X.filter fun x => x % d = x₀ % d).Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩
  have h1 : (X.filter fun x => ¬ x % d = x₀ % d).Nonempty :=
    ⟨x₁, mem_filter.mpr ⟨hx₁, fun h => hne h.symm⟩⟩
  have hc0 := card_add_card_le_card_add_add_one h0 hY
  have hc1 := card_add_card_le_card_add_add_one h1 hY
  obtain ⟨y₀, hy₀⟩ := hY
  have hres : ∀ x ∈ X, ∀ y ∈ Y, (x + y) % d = (x₀ + y₀) % d ↔ x % d = x₀ % d := by
    intro x _ y hy
    have hyy := hYd y hy y₀ hy₀
    constructor
    · intro h
      have h' : (x + y) % d = (x₀ + y) % d := by
        rw [h, Nat.add_mod x₀ y₀, Nat.add_mod x₀ y, hyy]
      exact Nat.ModEq.add_right_cancel' y h'
    · intro h
      rw [Nat.add_mod, h, hyy, ← Nat.add_mod]
  have hle := card_add_card_le_of_disjoint (S := X + Y)
    (E₁ := (X.filter fun x => x % d = x₀ % d) + Y)
    (E₂ := (X.filter fun x => ¬ x % d = x₀ % d) + Y)
    (add_subset_add_right (filter_subset _ _)) (add_subset_add_right (filter_subset _ _))
    (by
      intro z hz hz'
      rw [mem_add] at hz hz'
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      obtain ⟨x', hx', y', hy', hxy⟩ := hz'
      rw [mem_filter] at hx hx'
      have e1 := (hres x hx.1 y hy).mpr hx.2
      have e2 := (hres x' hx'.1 y' hy').not.mpr hx'.2
      rw [hxy] at e2
      exact e2 e1)
  omega

/-! ### Upper parts -/

/-- The part of `M` at and above `t`, translated down by `t`. -/
def top (M : Finset ℕ) (t : ℕ) : Finset ℕ := (M.filter fun x => t ≤ x).image fun x => x - t

theorem mem_top : x ∈ top M t ↔ x + t ∈ M := by
  simp only [top, mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, hty⟩, rfl⟩
    rwa [Nat.sub_add_cancel hty]
  · intro h
    exact ⟨x + t, ⟨h, Nat.le_add_left _ _⟩, by omega⟩

theorem card_top (M : Finset ℕ) (t : ℕ) : (top M t).card = countGe M t := by
  apply card_image_of_injOn
  intro x hx y hy hxy
  rw [mem_coe, mem_filter] at hx hy
  have hxy' : x - t = y - t := hxy
  omega

/-- The sum of two upper parts is a translate of the sum of the two tops. -/
theorem card_filter_add_filter (M N : Finset ℕ) (s t : ℕ) :
    ((M.filter fun x => s ≤ x) + (N.filter fun y => t ≤ y)).card = (top M s + top N t).card := by
  have h : (M.filter fun x => s ≤ x) + (N.filter fun y => t ≤ y) =
      (top M s + top N t).image fun z => z + (s + t) := by
    ext z
    simp only [mem_add, mem_filter, mem_image, mem_top]
    constructor
    · rintro ⟨x, ⟨hx, hsx⟩, y, ⟨hy, hty⟩, rfl⟩
      refine ⟨(x - s) + (y - t), ⟨x - s, ?_, y - t, ?_, rfl⟩, by omega⟩
      · rwa [Nat.sub_add_cancel hsx]
      · rwa [Nat.sub_add_cancel hty]
    · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨x + s, ⟨hx, Nat.le_add_left _ _⟩, y + t, ⟨hy, Nat.le_add_left _ _⟩, by omega⟩
  rw [h, card_image_of_injective _ fun a b h => by simpa using h]

/-! ### Reflection -/

/-- Reflection of `M` in `[0, b]`: the set `{b - x : x ∈ M}`. -/
def reflect (M : Finset ℕ) (b : ℕ) : Finset ℕ := M.image fun x => b - x

theorem mem_reflect (hM : ∀ x ∈ M, x ≤ b) : x ∈ reflect M b ↔ x ≤ b ∧ b - x ∈ M := by
  simp only [reflect, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := hM y hy
    refine ⟨Nat.sub_le _ _, ?_⟩
    rwa [Nat.sub_sub_self this]
  · rintro ⟨hx, h⟩
    exact ⟨b - x, h, Nat.sub_sub_self hx⟩

theorem sub_mem_reflect (hx : x ∈ M) : b - x ∈ reflect M b :=
  mem_image.mpr ⟨x, hx, rfl⟩

theorem le_of_mem_reflect (hx : x ∈ reflect M b) : x ≤ b := by
  simp only [reflect, mem_image] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact Nat.sub_le _ _

theorem card_reflect (hM : ∀ x ∈ M, x ≤ b) : (reflect M b).card = M.card :=
  card_image_of_injOn fun x hx y hy hxy => by
    have := hM x hx
    have := hM y hy
    have hxy' : b - x = b - y := hxy
    omega

theorem card_reflect_add_reflect (hM : ∀ x ∈ M, x ≤ b) (hN : ∀ y ∈ N, y ≤ c) :
    (reflect M b + reflect N c).card = (M + N).card := by
  have h : reflect M b + reflect N c = (M + N).image fun z => b + c - z := by
    ext z
    simp only [reflect, mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      have := hM x hx
      have := hN y hy
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by omega⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      have := hM x hx
      have := hN y hy
      exact ⟨b - x, ⟨x, hx, rfl⟩, c - y, ⟨y, hy, rfl⟩, by omega⟩
  rw [h]
  apply card_image_of_injOn
  intro z hz w hw hzw
  rw [mem_coe, mem_add] at hz hw
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  obtain ⟨x', hx', y', hy', rfl⟩ := hw
  have := hM x hx
  have := hN y hy
  have := hM x' hx'
  have := hN y' hy'
  have hzw' : b + c - (x + y) = b + c - (x' + y') := hzw
  omega

/-- The elements of `M` at or above `b - s` reflect to elements at or below `s`. -/
theorem countGe_le_countLe_reflect (hM : ∀ x ∈ M, x ≤ b) (s : ℕ) :
    countGe M (b - s) ≤ countLe (reflect M b) s := by
  unfold countGe countLe
  have hinj : Set.InjOn (fun x => b - x) (M.filter fun x => b - s ≤ x : Finset ℕ) := by
    intro x hx y hy hxy
    rw [mem_coe, mem_filter] at hx hy
    have := hM x hx.1
    have := hM y hy.1
    have hxy' : b - x = b - y := hxy
    omega
  rw [← card_image_of_injOn hinj]
  apply card_le_card
  intro z hz
  simp only [mem_image, mem_filter] at hz
  obtain ⟨x, ⟨hx, hxs⟩, rfl⟩ := hz
  exact mem_filter.mpr ⟨sub_mem_reflect hx, by omega⟩

/-! ### Positive differences -/

/-- The set of positive differences `x - y` (`y < x`) of elements of `A`. -/
def posDiffs (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter fun p => p.2 < p.1).image fun p => p.1 - p.2

theorem mem_posDiffs {A : Finset ℕ} {d : ℕ} :
    d ∈ posDiffs A ↔ ∃ x ∈ A, ∃ y ∈ A, y < x ∧ x - y = d := by
  simp only [posDiffs, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl⟩
    exact ⟨x, hx, y, hy, hlt, rfl⟩
  · rintro ⟨x, hx, y, hy, hlt, rfl⟩
    exact ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl⟩

end ClassicalSchur.Freiman
