/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib

/-!
# Freiman's theorem for two dense sets

Let `M`, `N` be finite sets of non-negative integers that both contain `0`, with largest
elements `b` and `c ≤ b`. This file proves `b + |N| ≤ |M + N|` when `b + 3 ≤ |M| + |N|`, and
also when `c < b` and `b + 2 = |M| + |N|`. This is Theorem X of J. Steinig, *On Freiman's
theorems concerning the sum of two finite sets of integers*, Astérisque 258 (1999), 129–140,
whose proof (§3.1) is followed here; the theorem is due to G. A. Freiman, Izv. Vyssh. Uchebn.
Zaved. Mat. 3(28) (1962), 151–157.

## Main results

* `card_add_ge_of_dense`: the theorem stated above.
* `card_add_ge_of_dense_of_max_eq`: if `M` and `N` have the same largest element `b` and
  `b + 3 ≤ |M| + |N|`, then `b + max |M| |N| ≤ |M + N|`.

## Proof outline

Call a number `g < b` with `g ∉ M` a hole of `M`; there are `b + 1 - |M|` holes. A counting
argument shows that every hole `g` has `g ∈ M + N` or `g + b ∈ M + N`. The sets `M`,
`{b + y : y ∈ N, y ≠ 0}` and the set of holes, each hole `g` replaced by `g + b` when
`g ∉ M + N`, are pairwise disjoint subsets of `M + N` with `|M|`, `|N| - 1` and `b + 1 - |M|`
elements.
-/

open Finset
open scoped Pointwise

namespace ClassicalSchur.Freiman

/-- If `b` is the largest element of `M`, then `M` and the set of numbers below `b` that are
not in `M` have `b + 1` elements in total. -/
private theorem card_range_sdiff_add_card {M : Finset ℕ} {b : ℕ} (hbM : b ∈ M)
    (hMb : ∀ x ∈ M, x ≤ b) : (range b \ M).card + M.card = b + 1 := by
  have hsub : M ⊆ range (b + 1) := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hMb x hx))
  have heq : range b \ M = range (b + 1) \ M := by
    ext x
    simp only [mem_sdiff, mem_range]
    constructor
    · rintro ⟨hx, hxM⟩
      exact ⟨by omega, hxM⟩
    · rintro ⟨hx, hxM⟩
      have hne : x ≠ b := by
        rintro rfl
        exact hxM hbM
      exact ⟨by omega, hxM⟩
  rw [heq, card_sdiff_add_card_eq_card hsub, card_range]

/-- The map that sends `y ≤ g` to `g - y` and `y > g` to `g + b - y` is injective on every set
of numbers below `b`. -/
private theorem injOn_fold {S : Finset ℕ} {b : ℕ} (g : ℕ) (hS : ∀ y ∈ S, y < b) :
    Set.InjOn (fun y => if y ≤ g then g - y else g + b - y) (S : Set ℕ) := by
  intro y hy y' hy' hyy
  have hyb := hS y (mem_coe.mp hy)
  have hyb' := hS y' (mem_coe.mp hy')
  have hyy' : (if y ≤ g then g - y else g + b - y) =
      if y' ≤ g then g - y' else g + b - y' := hyy
  split_ifs at hyy' <;> omega

/-- If a subset `S` of `N` consists of numbers below `b` and has more elements than there are
numbers below `b` outside `M`, then every `g < b` satisfies `g ∈ M + N` or `g + b ∈ M + N`. -/
private theorem mem_add_or_add_mem_add_of_card_lt {M N S : Finset ℕ} {b g : ℕ} (hSN : S ⊆ N)
    (hS : ∀ y ∈ S, y < b) (hgb : g < b) (hcard : (range b \ M).card < S.card) :
    g ∈ M + N ∨ g + b ∈ M + N := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hg1, hg2⟩ := hcon
  have hsub : S.image (fun y => if y ≤ g then g - y else g + b - y) ⊆ range b \ M := by
    intro z hz
    rw [mem_image] at hz
    obtain ⟨y, hy, hyz⟩ := hz
    have hyb := hS y hy
    have hyz' : (if y ≤ g then g - y else g + b - y) = z := hyz
    rw [mem_sdiff, mem_range]
    split_ifs at hyz' with hyg
    · refine ⟨by omega, fun hmem => hg1 (mem_add.mpr ⟨g - y, ?_, y, hSN hy, by omega⟩)⟩
      rwa [hyz']
    · refine ⟨by omega, fun hmem => hg2 (mem_add.mpr ⟨g + b - y, ?_, y, hSN hy, by omega⟩)⟩
      rwa [hyz']
  have hle := card_le_card hsub
  rw [card_image_of_injOn (injOn_fold g hS)] at hle
  omega

/-- Under the hypotheses of `card_add_ge_of_dense`, every `g < b` satisfies `g ∈ M + N` or
`g + b ∈ M + N`. -/
private theorem mem_add_or_add_mem_add {M N : Finset ℕ} {b c g : ℕ} (hbM : b ∈ M)
    (hcN : c ∈ N) (hMb : ∀ x ∈ M, x ≤ b) (hNc : ∀ y ∈ N, y ≤ c)
    (h : (c ≤ b ∧ b + 3 ≤ M.card + N.card) ∨ (c < b ∧ b + 2 = M.card + N.card))
    (hgb : g < b) : g ∈ M + N ∨ g + b ∈ M + N := by
  have hholes := card_range_sdiff_add_card hbM hMb
  rcases h with ⟨hcb, hcard⟩ | ⟨hcb, hcard⟩
  · refine mem_add_or_add_mem_add_of_card_lt (erase_subset c N) (fun y hy => ?_) hgb ?_
    · rw [mem_erase] at hy
      have hyc := hNc y hy.2
      have hne := hy.1
      omega
    · rw [card_erase_of_mem hcN]
      omega
  · refine mem_add_or_add_mem_add_of_card_lt (Finset.Subset.refl N) (fun y hy => ?_) hgb ?_
    · have hyc := hNc y hy
      omega
    · omega

/-- The numbers below `b` that are not in `M`, each one increased by `b` unless it lies in
`A`. -/
private def shiftedHoles (M A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  (range b \ M).image fun g => if g ∈ A then g else g + b

/-- `shiftedHoles M A b` has as many elements as there are numbers below `b` outside `M`. -/
private theorem card_shiftedHoles (M A : Finset ℕ) (b : ℕ) :
    (shiftedHoles M A b).card = (range b \ M).card := by
  unfold shiftedHoles
  apply card_image_of_injOn
  intro g hg g' hg' hgg
  rw [mem_coe, mem_sdiff, mem_range] at hg hg'
  obtain ⟨hgb, -⟩ := hg
  obtain ⟨hgb', -⟩ := hg'
  have hgg' : (if g ∈ A then g else g + b) = if g' ∈ A then g' else g' + b := hgg
  split_ifs at hgg' <;> omega

/-- Every element of `shiftedHoles M A b` is `g` or `g + b` for some `g < b` outside `M`,
according to whether `g ∈ A` or `g ∉ A`. -/
private theorem exists_of_mem_shiftedHoles {M A : Finset ℕ} {b z : ℕ}
    (hz : z ∈ shiftedHoles M A b) :
    ∃ g, g < b ∧ g ∉ M ∧ (g ∈ A ∧ z = g ∨ g ∉ A ∧ z = g + b) := by
  unfold shiftedHoles at hz
  rw [mem_image] at hz
  obtain ⟨g, hg, hgz⟩ := hz
  rw [mem_sdiff, mem_range] at hg
  have hgz' : (if g ∈ A then g else g + b) = z := hgz
  refine ⟨g, hg.1, hg.2, ?_⟩
  split_ifs at hgz' with hgA
  · exact Or.inl ⟨hgA, hgz'.symm⟩
  · exact Or.inr ⟨hgA, hgz'.symm⟩

/-- **Freiman's theorem for two dense sets** (Steinig 1999, Theorem X). Let `M` and `N` be
finite sets of non-negative integers that both contain `0`, with largest elements `b` and `c`.
If `c ≤ b` and `b + 3 ≤ |M| + |N|`, or if `c < b` and `b + 2 = |M| + |N|`, then
`b + |N| ≤ |M + N|`. -/
theorem card_add_ge_of_dense {M N : Finset ℕ} {b c : ℕ}
    (h0M : 0 ∈ M) (h0N : 0 ∈ N) (hbM : b ∈ M) (hcN : c ∈ N)
    (hMb : ∀ x ∈ M, x ≤ b) (hNc : ∀ y ∈ N, y ≤ c)
    (h : (c ≤ b ∧ b + 3 ≤ M.card + N.card) ∨ (c < b ∧ b + 2 = M.card + N.card)) :
    b + N.card ≤ (M + N).card := by
  have hholes := card_range_sdiff_add_card hbM hMb
  have hNpos : 0 < N.card := card_pos.mpr ⟨0, h0N⟩
  have hcB : ((N.erase 0).image fun y => b + y).card = N.card - 1 := by
    rw [card_image_of_injective _ (add_right_injective b), card_erase_of_mem h0N]
  have hA : M ⊆ M + N := fun x hx => mem_add.mpr ⟨x, hx, 0, h0N, add_zero x⟩
  have hB : ((N.erase 0).image fun y => b + y) ⊆ M + N := by
    intro z hz
    rw [mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact add_mem_add hbM (mem_of_mem_erase hy)
  have hC : shiftedHoles M (M + N) b ⊆ M + N := by
    intro z hz
    obtain ⟨g, hgb, -, ⟨hgA, rfl⟩ | ⟨hgA, rfl⟩⟩ := exists_of_mem_shiftedHoles hz
    · exact hgA
    · exact (mem_add_or_add_mem_add hbM hcN hMb hNc h hgb).resolve_left hgA
  have hAB : Disjoint M ((N.erase 0).image fun y => b + y) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_image] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    have hy0 := (mem_erase.mp hy).1
    have hxb := hMb x hx
    have hyx' : b + y = x := hyx
    omega
  have hAC : Disjoint M (shiftedHoles M (M + N) b) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨g, -, hgM, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := exists_of_mem_shiftedHoles hx'
    · exact hgM hx
    · have hg0 : g ≠ 0 := by
        rintro rfl
        exact hgM h0M
      have hxb := hMb _ hx
      omega
  have hBC : Disjoint ((N.erase 0).image fun y => b + y) (shiftedHoles M (M + N) b) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_image] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hyx' : b + y = x := hyx
    obtain ⟨g, hgb, -, ⟨-, hxg⟩ | ⟨hgA, hxg⟩⟩ := exists_of_mem_shiftedHoles hx'
    · omega
    · have hgy : g = y := by omega
      refine hgA (mem_add.mpr ⟨0, h0M, g, ?_, zero_add g⟩)
      rw [hgy]
      exact mem_of_mem_erase hy
  have hle := card_le_card (union_subset (union_subset hA hB) hC)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hAC, hBC⟩), card_union_of_disjoint hAB,
    hcB, card_shiftedHoles] at hle
  omega

/-- **Freiman's theorem for two dense sets with the same largest element.** Let `M` and `N` be
finite sets of non-negative integers that both contain `0` and both have largest element `b`.
If `b + 3 ≤ |M| + |N|`, then `b + max |M| |N| ≤ |M + N|`. -/
theorem card_add_ge_of_dense_of_max_eq {M N : Finset ℕ} {b : ℕ}
    (h0M : 0 ∈ M) (h0N : 0 ∈ N) (hbM : b ∈ M) (hbN : b ∈ N)
    (hMb : ∀ x ∈ M, x ≤ b) (hNb : ∀ y ∈ N, y ≤ b) (h : b + 3 ≤ M.card + N.card) :
    b + max M.card N.card ≤ (M + N).card := by
  have h1 := card_add_ge_of_dense h0M h0N hbM hbN hMb hNb (Or.inl ⟨le_rfl, h⟩)
  have h2 := card_add_ge_of_dense h0N h0M hbN hbM hNb hMb (Or.inl ⟨le_rfl, by omega⟩)
  rw [add_comm N M] at h2
  rcases le_total M.card N.card with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

end ClassicalSchur.Freiman
