/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.DFSTPort.Sparse

/-!
# Freiman's theorems for one set: `A + A` and `A - A`

Let `A` be a finite set of naturals with `k` elements, least element `lo` and largest element
`hi`, such that no `d ≠ 1` divides all the differences `x - lo`.

* `card_add_self_ge`: `|A + A| ≥ min(3k - 3, k + (hi - lo))`. The theorem behind this bound is
  called the `3k - 3` theorem in Tao–Vu, *Additive Combinatorics*, Theorem 5.11, and Freiman's
  `3k - 4` theorem in other sources.
  The usual form for sets of integers (a set with `|A + A| ≤ 3k - 4` lies in an arithmetic
  progression with at most `|A + A| - k + 1` terms) is
  `ClassicalSchur.Freiman.exists_arithmeticProgression_of_card_add_self_le` in
  `ClassicalSchur.Freiman.Integers`.
* `card_posDiffs_ge_of_dense`, `card_posDiffs_ge_of_sparse`: the same bound for the difference
  set, stated for the set `posDiffs A` of positive differences: if `hi - lo ≤ 2k - 3` then
  `hi - lo + k ≤ 2 |posDiffs A| + 1`, and if `hi - lo ≥ 2k - 2` then
  `3k - 3 ≤ 2 |posDiffs A| + 1`.

The difference set `A - A` of integers has `2 |posDiffs A| + 1` elements. This identity is not
formalized here, so the restatements with `|A - A|` in the docstrings below are informal.

Both are special cases of Freiman's theorems for two sets (`card_add_ge_of_dense`,
`card_add_ge_of_sparse`): for `A + A` take `M = N = A - lo`; for `A - A` take `M = A - lo` and
`N = hi - A`.
-/

open Finset
open scoped Pointwise

namespace ClassicalSchur.Freiman

variable {A : Finset ℕ} {lo hi : ℕ}

private theorem top_facts (hlo : lo ∈ A) (hhi : hi ∈ A) (hA : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi) :
    0 ∈ top A lo ∧ hi - lo ∈ top A lo ∧ (∀ x ∈ top A lo, x ≤ hi - lo) ∧
      (top A lo).card = A.card := by
  refine ⟨mem_top.mpr (by simpa using hlo), mem_top.mpr ?_, fun x hx => ?_, ?_⟩
  · rw [Nat.sub_add_cancel (hA hi hhi).1]
    exact hhi
  · have := (hA _ (mem_top.mp hx)).2
    omega
  · rw [card_top]
    unfold countGe
    rw [filter_true_of_mem fun x hx => (hA x hx).1]

/-- The sum of `A - lo` and `hi - A` is the difference set of `A` translated by `hi - lo`; it
has at most `2 |posDiffs A| + 1` elements. -/
private theorem card_top_add_reflect_le (hA : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi) :
    (top A lo + reflect (top A lo) (hi - lo)).card ≤ 2 * (posDiffs A).card + 1 := by
  have hsub : top A lo + reflect (top A lo) (hi - lo) ⊆
      insert (hi - lo) (((posDiffs A).image fun d => hi - lo + d) ∪
        ((posDiffs A).image fun d => hi - lo - d)) := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    have hx := mem_top.mp hu
    simp only [reflect, mem_image] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have hy := mem_top.mp hw
    have h1 := hA _ hx
    have h2 := hA _ hy
    rw [mem_insert, mem_union, mem_image, mem_image]
    rcases lt_trichotomy u w with h | h | h
    · exact Or.inr (Or.inr ⟨w - u,
        mem_posDiffs.mpr ⟨w + lo, hy, u + lo, hx, by omega, by omega⟩, by omega⟩)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨u - w,
        mem_posDiffs.mpr ⟨u + lo, hx, w + lo, hy, by omega, by omega⟩, by omega⟩)
  have h1 := card_le_card hsub
  have h2 := card_insert_le (hi - lo) (((posDiffs A).image fun d => hi - lo + d) ∪
    ((posDiffs A).image fun d => hi - lo - d))
  have h3 := card_union_le ((posDiffs A).image fun d => hi - lo + d)
    ((posDiffs A).image fun d => hi - lo - d)
  have h4 := card_image_le (s := posDiffs A) (f := fun d => hi - lo + d)
  have h5 := card_image_le (s := posDiffs A) (f := fun d => hi - lo - d)
  omega

/-- **Freiman's bound for the difference set of a dense set.** If `A` has least element `lo`,
largest element `hi` and `hi - lo + 3 ≤ 2 |A|`, then `hi - lo + |A| ≤ 2 |posDiffs A| + 1`.
Informally (see the module docstring): `|A - A| ≥ |A| + (hi - lo)`. -/
theorem card_posDiffs_ge_of_dense (A : Finset ℕ) (lo hi : ℕ) (hlo : lo ∈ A) (hhi : hi ∈ A)
    (hA : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi) (h : hi - lo + 3 ≤ 2 * A.card) :
    hi - lo + A.card ≤ 2 * (posDiffs A).card + 1 := by
  obtain ⟨h0, hL, hle, hcard⟩ := top_facts hlo hhi hA
  have h0' : 0 ∈ reflect (top A lo) (hi - lo) := by
    simpa using sub_mem_reflect (b := hi - lo) hL
  have hL' : hi - lo ∈ reflect (top A lo) (hi - lo) := by
    simpa using sub_mem_reflect (b := hi - lo) h0
  have hcard' := card_reflect hle
  have hX := card_add_ge_of_dense_of_max_eq h0 h0' hL hL' hle
    (fun y hy => le_of_mem_reflect hy) (by rw [hcard', hcard]; omega)
  rw [hcard', hcard, max_self] at hX
  have hD := card_top_add_reflect_le hA
  omega

/-- **Freiman's bound for the difference set of a sparse set.** If `A` has least element
`lo`, largest element `hi`, no `d ≠ 1` divides all differences `x - lo`, and
`2 |A| ≤ hi - lo + 2`, then `3 |A| ≤ 2 |posDiffs A| + 4`. Informally (see the module
docstring): `|A - A| ≥ 3 |A| - 3`. -/
theorem card_posDiffs_ge_of_sparse (A : Finset ℕ) (lo hi : ℕ) (hlo : lo ∈ A) (hhi : hi ∈ A)
    (hA : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi) (hcop : ∀ d, (∀ x ∈ A, d ∣ x - lo) → d = 1)
    (h : 2 * A.card ≤ hi - lo + 2) : 3 * A.card ≤ 2 * (posDiffs A).card + 4 := by
  obtain ⟨h0, hL, hle, hcard⟩ := top_facts hlo hhi hA
  have h0' : 0 ∈ reflect (top A lo) (hi - lo) := by
    simpa using sub_mem_reflect (b := hi - lo) hL
  have hL' : hi - lo ∈ reflect (top A lo) (hi - lo) := by
    simpa using sub_mem_reflect (b := hi - lo) h0
  have hcard' := card_reflect hle
  have hX := card_add_ge_of_sparse h0 h0' hL hL' hle (fun y hy => le_of_mem_reflect hy)
    (by rw [hcard', hcard, max_self]; omega)
    (fun d hM _ => hcop d fun x hx => hM _ (mem_top.mpr (by
      rw [Nat.sub_add_cancel (hA x hx).1]
      exact hx)))
  rw [hcard', hcard, min_self] at hX
  have hD := card_top_add_reflect_le hA
  omega

/-- **Freiman's `3k - 3` theorem** (Tao–Vu, Theorem 5.11; called the `3k - 4` theorem in other
sources). If `A` has least element `lo`, largest element `hi`, and no `d ≠ 1` divides all
differences `x - lo`, then `|A + A| ≥ min(3 |A| - 3, |A| + (hi - lo))`. In the usual form of
the theorem: a finite set `A` of integers with `|A + A| ≤ 3 |A| - 4` lies in an arithmetic
progression with at most `|A + A| - |A| + 1` terms. -/
theorem card_add_self_ge (A : Finset ℕ) (lo hi : ℕ) (hlo : lo ∈ A) (hhi : hi ∈ A)
    (hA : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi) (hcop : ∀ d, (∀ x ∈ A, d ∣ x - lo) → d = 1) :
    min (3 * A.card - 3) (A.card + (hi - lo)) ≤ (A + A).card := by
  obtain ⟨h0, hL, hle, hcard⟩ := top_facts hlo hhi hA
  have hAA : (A + A).card = (top A lo + top A lo).card := by
    have := card_filter_add_filter A A lo lo
    rwa [filter_true_of_mem fun x hx => (hA x hx).1] at this
  rw [hAA]
  rcases Nat.lt_or_ge (hi - lo + 2) (2 * A.card) with hd | hsp
  · have hX := card_add_ge_of_dense_of_max_eq h0 h0 hL hL hle hle (by rw [hcard]; omega)
    rw [hcard, max_self] at hX
    omega
  · have hX := card_add_ge_of_sparse h0 h0 hL hL hle hle (by rw [hcard, max_self]; omega)
      (fun d hM _ => hcop d fun x hx => hM _ (mem_top.mpr (by
        rw [Nat.sub_add_cancel (hA x hx).1]
        exact hx)))
    rw [hcard, min_self] at hX
    omega

end ClassicalSchur.Freiman
