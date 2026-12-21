/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.DFSTPort.Basic
import ClassicalSchur.DFSTPort.Dense

/-!
# Freiman's theorem for two sparse sets

Let `M`, `N` be finite sets of non-negative integers that contain `0`, with largest elements
`b` and `c`. If `max b c ≥ |M| + |N| - 2` and no `d > 1` divides every element of `M ∪ N`,
then `|M + N| ≥ |M| + |N| - 3 + min(|M|, |N|)` (`card_add_ge_of_sparse`).

This is Theorem XI of J. Steinig, *On Freiman's theorems concerning the sum of two finite
sets of integers*, Astérisque 258 (1999), 129–140, which gives a detailed proof of a theorem
of G. A. Freiman (Izv. Vyssh. Uchebn. Zaved. Mat. 3(28) (1962), 151–157). The proof here
follows Steinig §3.2: induction on `|M| + |N|`, with the counting functions
`countLe M s + countLe N s` in place of Steinig's `B(s) + C(s) + 2`.
`docs/classical-schur-s6/freiman-two-set-plan.md` §5 has the proof in this notation.

## Main definitions

* `IsNormalizedPair M N b c`: both sets contain `0`; `b = max M`, `c = max N`.
* `IsSparsePair M N b c`: the hypotheses of the theorem.
* `SparseBound M N`: the conclusion, `|M| + |N| + min(|M|, |N|) ≤ |M + N| + 3`.

## Main results

* `card_add_ge_of_sparse`: the theorem.
-/

open Finset
open scoped Pointwise

namespace ClassicalSchur.Freiman

variable {M N : Finset ℕ} {b c : ℕ}

/-! ### Hypotheses and conclusion -/

/-- Both sets contain `0`, and `b`, `c` are their largest elements. -/
structure IsNormalizedPair (M N : Finset ℕ) (b c : ℕ) : Prop where
  zero_left : 0 ∈ M
  zero_right : 0 ∈ N
  max_left : b ∈ M
  max_right : c ∈ N
  le_left : ∀ x ∈ M, x ≤ b
  le_right : ∀ y ∈ N, y ≤ c

theorem IsNormalizedPair.symm (h : IsNormalizedPair M N b c) : IsNormalizedPair N M c b :=
  ⟨h.zero_right, h.zero_left, h.max_right, h.max_left, h.le_right, h.le_left⟩

theorem IsNormalizedPair.reflect (h : IsNormalizedPair M N b c) :
    IsNormalizedPair (reflect M b) (reflect N c) b c where
  zero_left := by simpa using sub_mem_reflect (b := b) h.max_left
  zero_right := by simpa using sub_mem_reflect (b := c) h.max_right
  max_left := by simpa using sub_mem_reflect (b := b) h.zero_left
  max_right := by simpa using sub_mem_reflect (b := c) h.zero_right
  le_left := fun _ hx => le_of_mem_reflect hx
  le_right := fun _ hy => le_of_mem_reflect hy

/-- The hypotheses of Freiman's theorem for two sparse sets: a normalized pair with
`|M| + |N| ≤ max b c + 2` such that no `d ≠ 1` divides every element of `M` and of `N`. -/
structure IsSparsePair (M N : Finset ℕ) (b c : ℕ) : Prop where
  norm : IsNormalizedPair M N b c
  size : M.card + N.card ≤ max b c + 2
  coprime : ∀ d, (∀ x ∈ M, d ∣ x) → (∀ y ∈ N, d ∣ y) → d = 1

theorem IsSparsePair.symm (h : IsSparsePair M N b c) : IsSparsePair N M c b where
  norm := h.norm.symm
  size := by
    rw [add_comm, max_comm]
    exact h.size
  coprime := fun d hN hM => h.coprime d hM hN

theorem IsSparsePair.reflect (h : IsSparsePair M N b c) :
    IsSparsePair (reflect M b) (reflect N c) b c where
  norm := h.norm.reflect
  size := by
    rw [card_reflect h.norm.le_left, card_reflect h.norm.le_right]
    exact h.size
  coprime := by
    intro d hM hN
    refine h.coprime d (fun x hx => ?_) (fun y hy => ?_)
    · have h1 : d ∣ b := by simpa using hM _ (sub_mem_reflect (b := b) h.norm.zero_left)
      have h2 : d ∣ b - x := hM _ (sub_mem_reflect hx)
      have h3 := Nat.dvd_sub h1 h2
      rwa [Nat.sub_sub_self (h.norm.le_left x hx)] at h3
    · have h1 : d ∣ c := by simpa using hN _ (sub_mem_reflect (b := c) h.norm.zero_right)
      have h2 : d ∣ c - y := hN _ (sub_mem_reflect hy)
      have h3 := Nat.dvd_sub h1 h2
      rwa [Nat.sub_sub_self (h.norm.le_right y hy)] at h3

/-- The conclusion of Freiman's theorem for two sparse sets:
`|M| + |N| + min(|M|, |N|) ≤ |M + N| + 3`. -/
def SparseBound (M N : Finset ℕ) : Prop :=
  M.card + N.card + min M.card N.card ≤ (M + N).card + 3

theorem SparseBound.symm (h : SparseBound M N) : SparseBound N M := by
  unfold SparseBound at h ⊢
  rwa [add_comm N.card, min_comm, add_comm N]

theorem SparseBound.of_reflect (hn : IsNormalizedPair M N b c)
    (h : SparseBound (reflect M b) (reflect N c)) : SparseBound M N := by
  unfold SparseBound at h ⊢
  rwa [card_reflect hn.le_left, card_reflect hn.le_right,
    card_reflect_add_reflect hn.le_left hn.le_right] at h

/-- The induction hypothesis: the bound holds for every sparse pair with fewer than `k`
elements in total. -/
def BoundBelow (k : ℕ) : Prop :=
  ∀ (M N : Finset ℕ) (b c : ℕ), M.card + N.card < k → IsSparsePair M N b c → SparseBound M N

theorem sparseBound_of_min_le_two (hM : M.Nonempty) (hN : N.Nonempty)
    (h : min M.card N.card ≤ 2) : SparseBound M N := by
  have := card_add_card_le_card_add_add_one hM hN
  unfold SparseBound
  omega

/-! ### Upper parts and the induction hypothesis -/

theorem countGe_zero (M : Finset ℕ) : countGe M 0 = M.card := by
  unfold countGe
  rw [filter_true_of_mem fun x _ => Nat.zero_le x]

theorem filter_zero_le (M : Finset ℕ) : (M.filter fun x => 0 ≤ x) = M :=
  filter_true_of_mem fun x _ => Nat.zero_le x

theorem countGe_anti (M : Finset ℕ) {s t : ℕ} (h : s ≤ t) : countGe M t ≤ countGe M s :=
  card_le_card fun x hx => by
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, h.trans hx.2⟩

/-- The induction hypothesis applied to the parts of `M` at and above `s` and of `N` at and
above `t`. -/
theorem BoundBelow.upper {k : ℕ} (ih : BoundBelow k) (hn : IsNormalizedPair M N b c) {s t : ℕ}
    (hs : s ∈ M) (ht : t ∈ N) (hk : countGe M s + countGe N t < k)
    (hsize : countGe M s + countGe N t ≤ max (b - s) (c - t) + 2)
    (hcop : ∀ d, (∀ x ∈ M, s ≤ x → d ∣ x - s) → (∀ y ∈ N, t ≤ y → d ∣ y - t) → d = 1) :
    countGe M s + countGe N t + min (countGe M s) (countGe N t) ≤
      ((M.filter fun x => s ≤ x) + (N.filter fun y => t ≤ y)).card + 3 := by
  have hsp : IsSparsePair (top M s) (top N t) (b - s) (c - t) :=
    { norm :=
        { zero_left := mem_top.mpr (by simpa using hs)
          zero_right := mem_top.mpr (by simpa using ht)
          max_left := mem_top.mpr (by
            rw [Nat.sub_add_cancel (hn.le_left s hs)]
            exact hn.max_left)
          max_right := mem_top.mpr (by
            rw [Nat.sub_add_cancel (hn.le_right t ht)]
            exact hn.max_right)
          le_left := fun x hx => by
            have := hn.le_left _ (mem_top.mp hx)
            omega
          le_right := fun y hy => by
            have := hn.le_right _ (mem_top.mp hy)
            omega }
      size := by
        rw [card_top, card_top]
        exact hsize
      coprime := fun d hM hN => hcop d
        (fun x hx hsx => hM _ (mem_top.mpr (by rwa [Nat.sub_add_cancel hsx])))
        (fun y hy hty => hN _ (mem_top.mpr (by rwa [Nat.sub_add_cancel hty]))) }
  have h := ih (top M s) (top N t) (b - s) (c - t) (by rw [card_top, card_top]; exact hk) hsp
  unfold SparseBound at h
  rwa [card_top, card_top, ← card_filter_add_filter] at h

/-! ### A crossing of the counting function (Steinig (3.15)–(3.29)) -/

private theorem sparseBound_of_crossing_aux (ih : BoundBelow (M.card + N.card))
    (hs : IsSparsePair M N b c) {r : ℕ} (hr : 1 ≤ r)
    (h1 : countLe M r + countLe N r = r + 2)
    (h2 : countLe M (r + 1) + countLe N (r + 1) = r + 4) (hrN : r ∈ N) : SparseBound M N := by
  have hn := hs.norm
  have hsM := countLe_succ_le M r
  have hsN := countLe_succ_le N r
  have hiM : r + 1 ∈ M := mem_of_countLe_lt (by omega)
  have hiN : r + 1 ∈ N := mem_of_countLe_lt (by omega)
  have hgM := countLe_add_countGe_of_mem hiM
  have hgN := countLe_add_countGe_of_mem hrN
  have hsize := hs.size
  have hcopN : ∀ d : ℕ, (∀ y ∈ N, r ≤ y → d ∣ y - r) → d = 1 := fun d hd =>
    Nat.dvd_one.mp (by simpa using hd (r + 1) hiN (Nat.le_succ r))
  have e1 : (M.filter fun x => x ≤ r + 1).card = countLe M (r + 1) := rfl
  have e2 : (N.filter fun y => y ≤ r + 1).card = countLe N (r + 1) := rfl
  have hE₁ := card_add_ge_of_dense_of_max_eq (M := M.filter fun x => x ≤ r + 1)
    (N := N.filter fun y => y ≤ r + 1) (b := r + 1)
    (mem_filter.mpr ⟨hn.zero_left, Nat.zero_le _⟩) (mem_filter.mpr ⟨hn.zero_right, Nat.zero_le _⟩)
    (mem_filter.mpr ⟨hiM, le_rfl⟩) (mem_filter.mpr ⟨hiN, le_rfl⟩)
    (fun x hx => (mem_filter.mp hx).2) (fun y hy => (mem_filter.mp hy).2) (by omega)
  have hE₁sub : (M.filter fun x => x ≤ r + 1) + (N.filter fun y => y ≤ r + 1) ⊆ M + N :=
    add_subset_add (filter_subset _ _) (filter_subset _ _)
  have hE₁le : ∀ z ∈ (M.filter fun x => x ≤ r + 1) + (N.filter fun y => y ≤ r + 1),
      z ≤ 2 * r + 2 := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  by_cases hrM : r ∈ M
  · -- both sets contain `r` and `r + 1`
    have hgM' := countLe_add_countGe_of_mem hrM
    have hE₂ := ih.upper hn hrM hrN (by omega) (by omega) (fun d _ hd => hcopN d hd)
    have hE₂sub : (M.filter fun x => r ≤ x) + (N.filter fun y => r ≤ y) ⊆ M + N :=
      add_subset_add (filter_subset _ _) (filter_subset _ _)
    have hE₂ge : ∀ z ∈ (M.filter fun x => r ≤ x) + (N.filter fun y => r ≤ y), 2 * r ≤ z := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      omega
    have hsep := card_add_card_le_of_separated hE₁sub hE₂sub hE₁le hE₂ge
    unfold SparseBound
    omega
  · have hE₂ := ih.upper hn hiM hrN (by omega) (by omega) (fun d _ hd => hcopN d hd)
    have hE₂sub : (M.filter fun x => r + 1 ≤ x) + (N.filter fun y => r ≤ y) ⊆ M + N :=
      add_subset_add (filter_subset _ _) (filter_subset _ _)
    have hE₂ge : ∀ z ∈ (M.filter fun x => r + 1 ≤ x) + (N.filter fun y => r ≤ y),
        2 * r + 1 ≤ z := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      omega
    by_cases hq : countLe M (r + 1) < countLe N (r + 1)
    · have hsep := card_add_card_le_of_separated hE₁sub hE₂sub hE₁le hE₂ge
      unfold SparseBound
      omega
    · -- the part of `M` below `r + 1` ends before `r`
      obtain ⟨c', hc'mem, hc'max⟩ : ∃ c' ∈ M.filter (fun x => x ≤ r),
          ∀ y ∈ M.filter (fun x => x ≤ r), y ≤ c' := by
        have hne : (M.filter fun x => x ≤ r).Nonempty :=
          ⟨0, mem_filter.mpr ⟨hn.zero_left, Nat.zero_le _⟩⟩
        exact ⟨_, max'_mem _ hne, fun y hy => le_max' _ _ hy⟩
      have hc'r := (mem_filter.mp hc'mem).2
      have e3 : (M.filter fun x => x ≤ r).card = countLe M r := rfl
      have hE₁' := card_add_ge_of_dense (M := N.filter fun y => y ≤ r + 1)
        (N := M.filter fun x => x ≤ r) (b := r + 1) (c := c')
        (mem_filter.mpr ⟨hn.zero_right, Nat.zero_le _⟩)
        (mem_filter.mpr ⟨hn.zero_left, Nat.zero_le _⟩)
        (mem_filter.mpr ⟨hiN, le_rfl⟩) hc'mem (fun y hy => (mem_filter.mp hy).2) hc'max
        (Or.inr ⟨by omega, by omega⟩)
      have hE₁'sub : (N.filter fun y => y ≤ r + 1) + (M.filter fun x => x ≤ r) ⊆ M + N := by
        intro z hz
        rw [add_comm]
        exact add_subset_add (filter_subset _ _) (filter_subset _ _) hz
      have hE₁'le : ∀ z ∈ (N.filter fun y => y ≤ r + 1) + (M.filter fun x => x ≤ r),
          z ≤ 2 * r := by
        intro z hz
        obtain ⟨y, hy, x, hx, rfl⟩ := mem_add.mp hz
        have := (mem_filter.mp hy).2
        have hxr := (mem_filter.mp hx).2
        have hxne : x ≠ r := fun h => hrM (h ▸ (mem_filter.mp hx).1)
        omega
      have hsep := card_add_card_le_of_separated hE₁'sub hE₂sub hE₁'le hE₂ge
      unfold SparseBound
      omega

/-- **Steinig (3.15)–(3.29).** If the counting function `countLe M s + countLe N s` passes
from `s + 2` at `s = r` to `s + 3` at `s = r + 1`, and `r ∈ M ∪ N`, then the bound holds. -/
theorem sparseBound_of_crossing (ih : BoundBelow (M.card + N.card))
    (hs : IsSparsePair M N b c) {r : ℕ} (hr : 1 ≤ r)
    (h1 : countLe M r + countLe N r = r + 2)
    (h2 : countLe M (r + 1) + countLe N (r + 1) = r + 4) (h3 : r ∈ M ∨ r ∈ N) :
    SparseBound M N := by
  rcases h3 with h | h
  · exact (sparseBound_of_crossing_aux (M := N) (N := M) (by rw [add_comm]; exact ih) hs.symm hr
      (by omega) (by omega) h).symm
  · exact sparseBound_of_crossing_aux ih hs hr h1 h2 h

/-- Between a point where the counting function is at most `s + 1` and a later point where it
is at least `s + 3`, there is a crossing as in `sparseBound_of_crossing`. -/
theorem exists_crossing {s₀ s₁ : ℕ} (h01 : s₀ < s₁)
    (h0 : countLe M s₀ + countLe N s₀ ≤ s₀ + 1)
    (h1 : s₁ + 3 ≤ countLe M s₁ + countLe N s₁) :
    ∃ r, s₀ < r ∧ r < s₁ ∧ countLe M r + countLe N r = r + 2 ∧
      countLe M (r + 1) + countLe N (r + 1) = r + 4 ∧ (r ∈ M ∨ r ∈ N) := by
  have hex : ∃ s, s₀ < s ∧ s + 3 ≤ countLe M s + countLe N s := ⟨s₁, h01, h1⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ s, s₀ < s → s < Nat.find hex → countLe M s + countLe N s ≤ s + 2 :=
    fun s hs hlt => by
      have := Nat.find_min hex hlt
      by_contra hcon
      exact this ⟨hs, by omega⟩
  have hle : Nat.find hex ≤ s₁ := Nat.find_min' hex ⟨h01, h1⟩
  generalize Nat.find hex = i at hspec hmin hle
  obtain ⟨hi0, hi⟩ := hspec
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  have hsM := countLe_succ_le M r
  have hsN := countLe_succ_le N r
  have hr0 : s₀ < r := by
    by_contra hge
    have hrs : r = s₀ := by omega
    subst hrs
    omega
  have hΦr := hmin r hr0 (by omega)
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hΦq : countLe M q + countLe N q ≤ q + 2 := by
    rcases Nat.lt_or_ge s₀ q with h | h
    · exact hmin q h (by omega)
    · have hqs : q = s₀ := by omega
      subst hqs
      omega
  refine ⟨q + 1, hr0, by omega, by omega, by omega, ?_⟩
  by_contra hcon
  push Not at hcon
  have := countLe_succ_of_notMem hcon.1
  have := countLe_succ_of_notMem hcon.2
  omega

/-- The first point `j + 1` where the counting function is at most `s + 1`. -/
theorem exists_first_deficit (hn : IsNormalizedPair M N b c) :
    ∃ j, countLe M (j + 1) + countLe N (j + 1) ≤ j + 2 ∧
      ∀ s ≤ j, s + 2 ≤ countLe M s + countLe N s := by
  have hex : ∃ s, countLe M s + countLe N s ≤ s + 1 :=
    ⟨M.card + N.card, by
      have := countLe_le_card M (M.card + N.card)
      have := countLe_le_card N (M.card + N.card)
      omega⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ s, s < Nat.find hex → s + 2 ≤ countLe M s + countLe N s := fun s hs => by
    have := Nat.find_min hex hs
    omega
  generalize Nat.find hex = t at hspec hmin
  have h0M := countLe_zero hn.zero_left
  have h0N := countLe_zero hn.zero_right
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by
    have : t ≠ 0 := by
      rintro rfl
      omega
    omega⟩
  exact ⟨j, by omega, fun s hs => hmin s (by omega)⟩

/-! ### Initial intervals of `M + N` -/

/-- If `M + N` contains `[0, |M| + |N| - 4]`, then the bound holds. -/
theorem sparseBound_of_low_interval (hs : IsSparsePair M N b c) (h4 : 4 ≤ M.card + N.card)
    (h : ∀ s, s + 4 ≤ M.card + N.card → s ∈ M + N) : SparseBound M N := by
  have hn := hs.norm
  have hE₁ : range (M.card + N.card - 3) ⊆ M + N := fun s hs' =>
    h s (by have := mem_range.mp hs'; omega)
  have hsize := hs.size
  unfold SparseBound
  rcases le_total c b with hcb | hbc
  · rw [max_eq_left hcb] at hsize
    have hE₂ : (N.image fun y => b + y) ⊆ M + N := fun z hz => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      exact add_mem_add hn.max_left hy
    have hcard : (N.image fun y => b + y).card = N.card :=
      card_image_of_injective _ fun x y h => by simpa using h
    have := card_add_card_le_of_disjoint hE₁ hE₂ (by
      intro s hs' hs''
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hs''
      have := mem_range.mp hs'
      omega)
    rw [card_range, hcard] at this
    omega
  · rw [max_eq_right hbc] at hsize
    have hE₂ : (M.image fun x => x + c) ⊆ M + N := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact add_mem_add hx hn.max_right
    have hcard : (M.image fun x => x + c).card = M.card :=
      card_image_of_injective _ fun x y h => by simpa using h
    have := card_add_card_le_of_disjoint hE₁ hE₂ (by
      intro s hs' hs''
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hs''
      have := mem_range.mp hs'
      omega)
    rw [card_range, hcard] at this
    omega

/-- If `M + N` contains `[0, j]`, `N ⊆ [0, j]`, `j < b` and the counting function at `j` is at
most `j + 2`, then the bound holds (Steinig, case `c_{n-1} < j + 1`). -/
theorem sparseBound_of_interval_of_max_le (hn : IsNormalizedPair M N b c) {j : ℕ}
    (hint : ∀ s ≤ j, s ∈ M + N) (hcj : c ≤ j) (hjb : j < b)
    (hΦ : countLe M j + countLe N j ≤ j + 2) : SparseBound M N := by
  have hN : countLe N j = N.card := countLe_eq_card fun y hy => (hn.le_right y hy).trans hcj
  have hG := countLe_add_countGe_succ M j
  have e : (M.filter fun x => j + 1 ≤ x).card = countGe M (j + 1) := rfl
  have hE₁ : range (j + 1) ⊆ M + N := fun s hs =>
    hint s (by have := mem_range.mp hs; omega)
  have hE₂ : (M.filter fun x => j + 1 ≤ x) ⊆ M + N := fun x hx => by
    simpa using add_mem_add (mem_filter.mp hx).1 hn.zero_right
  have hE₃ : ((N.erase 0).image fun y => b + y) ⊆ M + N := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact add_mem_add hn.max_left (mem_of_mem_erase hy)
  have hc₃ : ((N.erase 0).image fun y => b + y).card = N.card - 1 := by
    rw [card_image_of_injective _ fun x y h => by simpa using h,
      card_erase_of_mem hn.zero_right]
  have h23 := card_add_card_le_of_disjoint
    (S := (M.filter fun x => j + 1 ≤ x) ∪ ((N.erase 0).image fun y => b + y))
    subset_union_left subset_union_right (by
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
      have := hn.le_left _ (mem_filter.mp hx).1
      have := ne_of_mem_erase hy
      omega)
  have h123 := card_add_card_le_of_disjoint hE₁ (union_subset hE₂ hE₃) (by
    intro s hs hs'
    have := mem_range.mp hs
    rcases mem_union.mp hs' with h | h
    · have := (mem_filter.mp h).2
      omega
    · obtain ⟨y, -, rfl⟩ := mem_image.mp h
      omega)
  rw [card_range] at h123
  have hpos : 0 < N.card := card_pos.mpr ⟨0, hn.zero_right⟩
  unfold SparseBound
  omega

/-- If `M + N` contains `[0, j]` and the induction hypothesis applies to `M` and the part of
`N` at and above some `t > j`, then the bound holds, given the count `hcount`. -/
private theorem sparseBound_of_interval_of_upper (ih : BoundBelow (M.card + N.card))
    (hs : IsSparsePair M N b c) {j t : ℕ} (hint : ∀ s ≤ j, s ∈ M + N) (ht : t ∈ N)
    (hjt : j < t) (h1M : 1 ∈ M) (hsize : M.card + countGe N t ≤ max b (c - t) + 2)
    (hcount : N.card + min M.card N.card ≤ j + 1 + countGe N t + min M.card (countGe N t)) :
    SparseBound M N := by
  have hn := hs.norm
  have hlt : countGe N t < N.card := by
    have hsub : (N.filter fun y => t ≤ y) ⊆ N.erase 0 := fun y hy => by
      have := mem_filter.mp hy
      exact mem_erase.mpr ⟨by omega, this.1⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hn.zero_right] at this
    have hpos : 0 < N.card := card_pos.mpr ⟨0, hn.zero_right⟩
    have e : (N.filter fun y => t ≤ y).card = countGe N t := rfl
    omega
  have hE := ih.upper hn hn.zero_left ht (by rw [countGe_zero]; omega)
    (by rw [countGe_zero]; simpa using hsize)
    (fun d hd _ => Nat.dvd_one.mp (by simpa using hd 1 h1M (Nat.zero_le _)))
  rw [countGe_zero, filter_zero_le] at hE
  have hE₁ : range (j + 1) ⊆ M + N := fun s hs' =>
    hint s (by have := mem_range.mp hs'; omega)
  have hE₂ : M + (N.filter fun y => t ≤ y) ⊆ M + N := add_subset_add_left (filter_subset _ _)
  have := card_add_card_le_of_disjoint hE₁ hE₂ (by
    intro s hs' hs''
    have := mem_range.mp hs'
    obtain ⟨x, -, y, hy, rfl⟩ := mem_add.mp hs''
    have := (mem_filter.mp hy).2
    omega)
  rw [card_range] at this
  unfold SparseBound
  omega

/-- Elements of `M + N` outside the sum of the parts of `M` above `μ` and of `N` above `ν`:
the interval `[0, j]` and the sums `μp + y` with `y < ν`, with at most one exception. -/
private theorem card_upper_add_interval_le {j μ ν μp : ℕ} (hint : ∀ s ≤ j, s ∈ M + N)
    (hν : ν ∈ N) (hμp : μp ∈ M) (hjμp : j < μp) (hgapM : ∀ x ∈ M, μ < x → μp ≤ x)
    (hgapN : ∀ y ∈ N, ν < y → μp + ν ≤ μ + y) :
    ((M.filter fun x => μ ≤ x) + (N.filter fun y => ν ≤ y)).card + j + countLe N ν ≤
      (M + N).card + 1 := by
  have hcount : (N.filter fun y => y < ν).card + 1 = countLe N ν := by
    have h : (N.filter fun y => y ≤ ν) = insert ν (N.filter fun y => y < ν) := by
      ext y
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hy, hle⟩
        rcases Nat.lt_or_ge y ν with h | h
        · exact Or.inr ⟨hy, h⟩
        · exact Or.inl (by omega)
      · rintro (h | ⟨hy, hlt⟩)
        · exact ⟨h ▸ hν, h.le⟩
        · exact ⟨hy, hlt.le⟩
    unfold countLe
    rw [h, card_insert_of_notMem (by simp)]
  have himg : ((N.filter fun y => y < ν).image fun y => μp + y).card =
      (N.filter fun y => y < ν).card :=
    card_image_of_injective _ fun x y h => by simpa using h
  have hdisj : Disjoint (range (j + 1)) ((N.filter fun y => y < ν).image fun y => μp + y) := by
    rw [disjoint_left]
    intro s hs hs'
    have := mem_range.mp hs
    obtain ⟨y, -, rfl⟩ := mem_image.mp hs'
    omega
  have hFcard := card_union_of_disjoint hdisj
  rw [card_range, himg] at hFcard
  have hFsub : range (j + 1) ∪ ((N.filter fun y => y < ν).image fun y => μp + y) ⊆ M + N := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · exact hint z (by have := mem_range.mp h; omega)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact add_mem_add hμp (mem_filter.mp hy).1
  have hEsub : (M.filter fun x => μ ≤ x) + (N.filter fun y => ν ≤ y) ⊆ M + N :=
    add_subset_add (filter_subset _ _) (filter_subset _ _)
  have hinter : ((range (j + 1) ∪ ((N.filter fun y => y < ν).image fun y => μp + y)) ∩
      ((M.filter fun x => μ ≤ x) + (N.filter fun y => ν ≤ y))).card ≤ 1 := by
    have hsub : (range (j + 1) ∪ ((N.filter fun y => y < ν).image fun y => μp + y)) ∩
        ((M.filter fun x => μ ≤ x) + (N.filter fun y => ν ≤ y)) ⊆ {μ + ν} := by
      intro z hz
      obtain ⟨hzF, hzE⟩ := mem_inter.mp hz
      have hzlt : z < μp + ν := by
        rcases mem_union.mp hzF with h | h
        · have := mem_range.mp h
          omega
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          have := (mem_filter.mp hy).2
          omega
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hzE
      obtain ⟨hxM, hxμ⟩ := mem_filter.mp hx
      obtain ⟨hyN, hyν⟩ := mem_filter.mp hy
      have hxeq : x = μ := by
        by_contra hne
        have := hgapM x hxM (by omega)
        omega
      have hyeq : y = ν := by
        by_contra hne
        have := hgapN y hyN (by omega)
        omega
      rw [mem_singleton, hxeq, hyeq]
    simpa using card_le_card hsub
  have h1 := card_union_add_card_inter
    (range (j + 1) ∪ ((N.filter fun y => y < ν).image fun y => μp + y))
    ((M.filter fun x => μ ≤ x) + (N.filter fun y => ν ≤ y))
  have h2 := card_le_card (union_subset hFsub hEsub)
  omega

/-! ### Case I: the second largest elements are small -/

/-- **Steinig, Case I.** If all elements of `M` and `N` other than the largest ones are at most
`|M| + |N| - 5`, then the bound holds. -/
theorem sparseBound_of_second_small (ih : BoundBelow (M.card + N.card))
    (hs : IsSparsePair M N b c) (hm : 3 ≤ M.card) (hn : 3 ≤ N.card)
    (hM : ∀ x ∈ M, x ≠ b → x + 5 ≤ M.card + N.card)
    (hN : ∀ y ∈ N, y ≠ c → y + 5 ≤ M.card + N.card) : SparseBound M N := by
  have hcM : ∀ s, M.card + N.card ≤ s + 5 → M.card ≤ countLe M s + 1 := by
    intro s hs'
    have hsub : M.erase b ⊆ M.filter fun x => x ≤ s := fun x hx => by
      rw [mem_erase] at hx
      exact mem_filter.mpr ⟨hx.2, by have := hM x hx.2 hx.1; omega⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hs.norm.max_left] at this
    have e : (M.filter fun x => x ≤ s).card = countLe M s := rfl
    omega
  have hcN : ∀ s, M.card + N.card ≤ s + 5 → N.card ≤ countLe N s + 1 := by
    intro s hs'
    have hsub : N.erase c ⊆ N.filter fun y => y ≤ s := fun y hy => by
      rw [mem_erase] at hy
      exact mem_filter.mpr ⟨hy.2, by have := hN y hy.2 hy.1; omega⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hs.norm.max_right] at this
    have e : (N.filter fun y => y ≤ s).card = countLe N s := rfl
    omega
  by_cases hall : ∀ s, s + 4 ≤ M.card + N.card → s + 2 ≤ countLe M s + countLe N s
  · exact sparseBound_of_low_interval hs (by omega) fun s hs' => mem_add_of_countLe (hall s hs')
  · push Not at hall
    obtain ⟨s₀, hs₀, hlt⟩ := hall
    have h1 := hcM (M.card + N.card - 5) (by omega)
    have h2 := hcN (M.card + N.card - 5) (by omega)
    have hs₀' : s₀ < M.card + N.card - 5 := by
      by_contra hge
      have := hcM s₀ (by omega)
      have := hcN s₀ (by omega)
      omega
    obtain ⟨r, hr0, -, hr1, hr2, hr3⟩ :=
      exists_crossing (M := M) (N := N) hs₀' (by omega) (by omega)
    exact sparseBound_of_crossing ih hs (by omega) hr1 hr2 hr3

/-! ### Case II: reductions -/

/-- If the non-zero elements of `M` lie in one residue class modulo `d` and some element of `N`
is not divisible by `d`, then the bound holds. This lemma takes the place of Steinig's
Corollary 2.3 in the proof; it is not that corollary. -/
private theorem sparseBound_of_residue_class (hn : IsNormalizedPair M N b c) (hm : 2 ≤ M.card)
    {d y₁ : ℕ} (hres : ∀ x ∈ M, ∀ x' ∈ M, x ≠ 0 → x' ≠ 0 → x % d = x' % d)
    (hy₁ : y₁ ∈ N) (hdy : ¬ d ∣ y₁) : SparseBound M N := by
  have e1 := card_erase_of_mem hn.zero_left
  have hY : (M.erase 0).Nonempty := by
    rw [← card_pos, e1]
    omega
  have hne : 0 % d ≠ y₁ % d := by
    rw [Nat.zero_mod]
    intro h
    exact hdy (Nat.dvd_of_mod_eq_zero h.symm)
  have h1 := card_add_two_mul_card_le (X := N) (Y := M.erase 0) hY
    (fun y hy y' hy' => hres y (mem_of_mem_erase hy) y' (mem_of_mem_erase hy')
      (ne_of_mem_erase hy) (ne_of_mem_erase hy'))
    hn.zero_right hy₁ hne
  have hsub : N + M.erase 0 ⊆ M + N := by
    rw [add_comm M N]
    exact add_subset_add_left (erase_subset _ _)
  have h0 : ({0} : Finset ℕ) ⊆ M + N := by
    rw [singleton_subset_iff]
    simpa using add_mem_add hn.zero_left hn.zero_right
  have h2 := card_add_card_le_of_disjoint h0 hsub (by
    intro z hz hz'
    rw [mem_singleton] at hz
    subst hz
    obtain ⟨y, -, x, hx, hxy⟩ := mem_add.mp hz'
    have := ne_of_mem_erase hx
    omega)
  have e2 : ({0} : Finset ℕ).card = 1 := card_singleton 0
  unfold SparseBound
  omega

/-- **Steinig (3.34).** If the least positive elements `b₁`, `c₁` of `M`, `N` satisfy
`max (b - b₁) (c - c₁) ≥ |M| + |N| - 4`, and `1 ∉ M` or `1 ∉ N`, then the bound holds. -/
theorem sparseBound_of_one_notMem (ih : BoundBelow (M.card + N.card))
    (hs : IsSparsePair M N b c) (hm : 3 ≤ M.card) (hn : 3 ≤ N.card)
    (h330 : (∃ x ∈ M, x ≠ 0 ∧ M.card + N.card ≤ b - x + 4) ∨
      (∃ y ∈ N, y ≠ 0 ∧ M.card + N.card ≤ c - y + 4))
    (h1 : 1 ∉ M ∨ 1 ∉ N) : SparseBound M N := by
  have hnorm := hs.norm
  have eM := card_erase_of_mem hnorm.zero_left
  have eN := card_erase_of_mem hnorm.zero_right
  obtain ⟨b₁, hb₁M, hb₁pos, hb₁min⟩ : ∃ b₁ ∈ M, 0 < b₁ ∧ ∀ x ∈ M, x ≠ 0 → b₁ ≤ x := by
    have hne : (M.erase 0).Nonempty := by
      rw [← card_pos, eM]
      omega
    exact ⟨(M.erase 0).min' hne, mem_of_mem_erase (min'_mem _ hne),
      Nat.pos_of_ne_zero (ne_of_mem_erase (min'_mem _ hne)),
      fun x hx hx0 => min'_le _ _ (mem_erase.mpr ⟨hx0, hx⟩)⟩
  obtain ⟨c₁, hc₁N, hc₁pos, hc₁min⟩ : ∃ c₁ ∈ N, 0 < c₁ ∧ ∀ y ∈ N, y ≠ 0 → c₁ ≤ y := by
    have hne : (N.erase 0).Nonempty := by
      rw [← card_pos, eN]
      omega
    exact ⟨(N.erase 0).min' hne, mem_of_mem_erase (min'_mem _ hne),
      Nat.pos_of_ne_zero (ne_of_mem_erase (min'_mem _ hne)),
      fun y hy hy0 => min'_le _ _ (mem_erase.mpr ⟨hy0, hy⟩)⟩
  have hgM : countGe M b₁ + 1 = M.card := by
    have h : (M.filter fun x => b₁ ≤ x) = M.erase 0 := by
      ext x
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hx, hle⟩
        exact ⟨by omega, hx⟩
      · rintro ⟨hx0, hx⟩
        exact ⟨hx, hb₁min x hx hx0⟩
    unfold countGe
    rw [h, eM]
    omega
  have hgN : countGe N c₁ + 1 = N.card := by
    have h : (N.filter fun y => c₁ ≤ y) = N.erase 0 := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hy, hle⟩
        exact ⟨by omega, hy⟩
      · rintro ⟨hy0, hy⟩
        exact ⟨hy, hc₁min y hy hy0⟩
    unfold countGe
    rw [h, eN]
    omega
  by_cases hcop : ∀ d, (∀ x ∈ M, b₁ ≤ x → d ∣ x - b₁) → (∀ y ∈ N, c₁ ≤ y → d ∣ y - c₁) → d = 1
  · have hsize : countGe M b₁ + countGe N c₁ ≤ max (b - b₁) (c - c₁) + 2 := by
      rcases h330 with ⟨x, hx, hx0, hle⟩ | ⟨y, hy, hy0, hle⟩
      · have := hb₁min x hx hx0
        have := le_max_left (b - b₁) (c - c₁)
        omega
      · have := hc₁min y hy hy0
        have := le_max_right (b - b₁) (c - c₁)
        omega
    have hE := ih.upper hnorm hb₁M hc₁N (by omega) hsize hcop
    have hEsub : (M.filter fun x => b₁ ≤ x) + (N.filter fun y => c₁ ≤ y) ⊆ M + N :=
      add_subset_add (filter_subset _ _) (filter_subset _ _)
    have hEge : ∀ z ∈ (M.filter fun x => b₁ ≤ x) + (N.filter fun y => c₁ ≤ y),
        b₁ + c₁ ≤ z := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      omega
    have h0 : 0 ∈ M + N := by simpa using add_mem_add hnorm.zero_left hnorm.zero_right
    have hb₁' : b₁ ∈ M + N := by simpa using add_mem_add hb₁M hnorm.zero_right
    have hc₁' : c₁ ∈ M + N := by simpa using add_mem_add hnorm.zero_left hc₁N
    obtain ⟨w, hw, hw0, hwb, hwE⟩ : ∃ w ∈ M + N, w ≠ 0 ∧ w ≠ b₁ ∧
        w ∉ (M.filter fun x => b₁ ≤ x) + (N.filter fun y => c₁ ≤ y) := by
      by_cases hbc : b₁ = c₁
      · subst hbc
        have hb₁2 : b₁ ≠ 1 := by
          intro h
          rcases h1 with h' | h'
          · exact h' (h ▸ hb₁M)
          · exact h' (h ▸ hc₁N)
        have hW : ((M ∪ N).filter fun x => ¬ b₁ ∣ x).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
          exact hb₁2 (hs.coprime b₁ (fun x hx => not_not.mp (hemp (mem_union_left _ hx)))
            (fun y hy => not_not.mp (hemp (mem_union_right _ hy))))
        obtain ⟨w, hwW, hwmin⟩ : ∃ w ∈ (M ∪ N).filter (fun x => ¬ b₁ ∣ x),
            ∀ x ∈ (M ∪ N).filter (fun x => ¬ b₁ ∣ x), w ≤ x :=
          ⟨_, min'_mem _ hW, fun x hx => min'_le _ _ hx⟩
        obtain ⟨hwMN, hwd⟩ := mem_filter.mp hwW
        refine ⟨w, ?_, ?_, ?_, ?_⟩
        · rcases mem_union.mp hwMN with h | h
          · simpa using add_mem_add h hnorm.zero_right
          · simpa using add_mem_add hnorm.zero_left h
        · intro h
          exact hwd (h ▸ dvd_zero b₁)
        · intro h
          exact hwd (h ▸ dvd_rfl)
        · intro hE'
          obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp hE'
          obtain ⟨hxM, hxb⟩ := mem_filter.mp hx
          obtain ⟨hyN, hyb⟩ := mem_filter.mp hy
          have hdx : b₁ ∣ x := by
            by_contra hnd
            have := hwmin x (mem_filter.mpr ⟨mem_union_left _ hxM, hnd⟩)
            omega
          have hdy : b₁ ∣ y := by
            by_contra hnd
            have := hwmin y (mem_filter.mpr ⟨mem_union_right _ hyN, hnd⟩)
            omega
          exact hwd (hxy ▸ dvd_add hdx hdy)
      · exact ⟨c₁, hc₁', by omega, fun h => hbc h.symm, fun h => by
          have := hEge _ h
          omega⟩
    have h3 : ({0, b₁, w} : Finset ℕ) ⊆ M + N := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({0, b₁, w} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
    have h3E := card_add_card_le_of_disjoint h3 hEsub (by
      intro z hz hzE
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · have := hEge _ hzE
        omega
      · have := hEge _ hzE
        omega
      · exact hwE hzE)
    unfold SparseBound
    omega
  · push Not at hcop
    obtain ⟨d, hdM, hdN, hd1⟩ := hcop
    have keyM : ∀ x ∈ M, x ≠ 0 → b₁ % d = x % d := fun x hx hx0 =>
      (Nat.modEq_iff_dvd' (hb₁min x hx hx0)).mpr (hdM x hx (hb₁min x hx hx0))
    have keyN : ∀ y ∈ N, y ≠ 0 → c₁ % d = y % d := fun y hy hy0 =>
      (Nat.modEq_iff_dvd' (hc₁min y hy hy0)).mpr (hdN y hy (hc₁min y hy hy0))
    by_cases hall : ∀ y ∈ N, d ∣ y
    · have hnM : ¬ ∀ x ∈ M, d ∣ x := fun hM' => hd1 (hs.coprime d hM' hall)
      push Not at hnM
      obtain ⟨x₁, hx₁, hdx⟩ := hnM
      exact (sparseBound_of_residue_class hnorm.symm (by omega)
        (fun y hy y' hy' hy0 hy0' => (keyN y hy hy0).symm.trans (keyN y' hy' hy0'))
        hx₁ hdx).symm
    · push Not at hall
      obtain ⟨y₁, hy₁, hdy⟩ := hall
      exact sparseBound_of_residue_class hnorm (by omega)
        (fun x hx x' hx' hx0 hx0' => (keyM x hx hx0).symm.trans (keyM x' hx' hx0')) hy₁ hdy

/-- **Steinig, reduction to `|M| = |N|`.** If `|M| < |N|`, `1 ∈ M` and `c - 1 ∈ N`, then the
bound holds. -/
theorem sparseBound_of_card_lt (ih : BoundBelow (M.card + N.card)) (hs : IsSparsePair M N b c)
    (hlt : M.card < N.card) (h1M : 1 ∈ M) (hcN : c - 1 ∈ N) (hn : 2 ≤ N.card) :
    SparseBound M N := by
  have hnorm := hs.norm
  have e1 := card_erase_of_mem hnorm.max_right
  have hc : 1 ≤ c := by
    by_contra h0
    have hsub : N ⊆ {0} := fun y hy => by
      have := hnorm.le_right y hy
      rw [mem_singleton]
      omega
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have hsp : IsSparsePair M (N.erase c) b (c - 1) :=
    { norm :=
        { zero_left := hnorm.zero_left
          zero_right := mem_erase.mpr ⟨by omega, hnorm.zero_right⟩
          max_left := hnorm.max_left
          max_right := mem_erase.mpr ⟨by omega, hcN⟩
          le_left := hnorm.le_left
          le_right := fun y hy => by
            have := hnorm.le_right y (mem_of_mem_erase hy)
            have := ne_of_mem_erase hy
            omega }
      size := by
        rw [e1]
        have := hs.size
        omega
      coprime := fun d hM _ => Nat.dvd_one.mp (hM 1 h1M) }
  have hE := ih M (N.erase c) b (c - 1) (by rw [e1]; omega) hsp
  unfold SparseBound at hE ⊢
  have hsub : M + N.erase c ⊆ M + N := add_subset_add_left (erase_subset _ _)
  have htop : ({b + c} : Finset ℕ) ⊆ M + N := by
    rw [singleton_subset_iff]
    exact add_mem_add hnorm.max_left hnorm.max_right
  have h2 := card_add_card_le_of_disjoint htop hsub (by
    intro z hz hz'
    rw [mem_singleton] at hz
    subst hz
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp hz'
    have := hnorm.le_left x hx
    have := hnorm.le_right y (mem_of_mem_erase hy)
    have := ne_of_mem_erase hy
    omega)
  have e2 : ({b + c} : Finset ℕ).card = 1 := card_singleton _
  omega

/-! ### Case II: equal cardinalities -/

/-- **Steinig, Case II after the reductions.** `|M| = |N|`, `c ≤ b`, both sets contain `1`
and the predecessor of their largest element. -/
theorem sparseBound_of_card_eq (ih : BoundBelow (M.card + N.card)) (hs : IsSparsePair M N b c)
    (hm : 3 ≤ M.card) (hmn : M.card = N.card) (hcb : c ≤ b) (h1M : 1 ∈ M) (h1N : 1 ∈ N)
    (hbM : b - 1 ∈ M) (hcN : c - 1 ∈ N) : SparseBound M N := by
  have hn := hs.norm
  have hsize : 2 * M.card ≤ b + 2 := by
    have := hs.size
    rw [max_eq_left hcb] at this
    omega
  obtain ⟨j, hj1, hjmin⟩ := exists_first_deficit hn
  have hint : ∀ s ≤ j, s ∈ M + N := fun s hs' => mem_add_of_countLe (hjmin s hs')
  have hΦj := hjmin j le_rfl
  have hmM := countLe_mono M (Nat.le_add_right j 1)
  have hmN := countLe_mono N (Nat.le_add_right j 1)
  have hjM : j + 1 ∉ M := fun h => by
    have := countLe_succ_of_mem h
    omega
  have hjN : j + 1 ∉ N := fun h => by
    have := countLe_succ_of_mem h
    omega
  by_cases hlow : 2 * M.card ≤ j + 4
  · exact sparseBound_of_low_interval hs (by omega) fun s hs' => hint s (by omega)
  by_cases hcj : c ≤ j
  · exact sparseBound_of_interval_of_max_le hn hint hcj (by omega) (by omega)
  have hc3 : j + 3 ≤ c := by
    have h1 : c ≠ j + 1 := fun h => hjN (h ▸ hn.max_right)
    have h2 : c - 1 ≠ j + 1 := fun h => hjN (h ▸ hcN)
    omega
  have hj : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0
    exact hjM h1M
  have hp1 : 2 ≤ countLe M j := by
    have h0 := countLe_zero hn.zero_left
    have h1 := countLe_succ_of_mem (s := 0) h1M
    have := countLe_mono M (show 0 + 1 ≤ j from hj)
    omega
  have hp2 : 2 ≤ countLe N j := by
    have h0 := countLe_zero hn.zero_right
    have h1 := countLe_succ_of_mem (s := 0) h1N
    have := countLe_mono N (show 0 + 1 ≤ j from hj)
    omega
  obtain ⟨μp, hμpM, hjμp, hμpmin⟩ : ∃ μp ∈ M, j + 1 ≤ μp ∧ ∀ x ∈ M, j + 1 ≤ x → μp ≤ x := by
    have hne : (M.filter fun x => j + 1 ≤ x).Nonempty :=
      ⟨b, mem_filter.mpr ⟨hn.max_left, by omega⟩⟩
    exact ⟨_, (mem_filter.mp (min'_mem _ hne)).1, (mem_filter.mp (min'_mem _ hne)).2,
      fun x hx hjx => min'_le _ _ (mem_filter.mpr ⟨hx, hjx⟩)⟩
  obtain ⟨νp, hνpN, hjνp, hνpmin⟩ : ∃ νp ∈ N, j + 1 ≤ νp ∧ ∀ y ∈ N, j + 1 ≤ y → νp ≤ y := by
    have hne : (N.filter fun y => j + 1 ≤ y).Nonempty :=
      ⟨c, mem_filter.mpr ⟨hn.max_right, by omega⟩⟩
    exact ⟨_, (mem_filter.mp (min'_mem _ hne)).1, (mem_filter.mp (min'_mem _ hne)).2,
      fun y hy hjy => min'_le _ _ (mem_filter.mpr ⟨hy, hjy⟩)⟩
  have hgM : countGe M μp = countGe M (j + 1) := by
    unfold countGe
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx, hle⟩
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, hle⟩
      exact ⟨hx, hμpmin x hx hle⟩
  have hgN : countGe N νp = countGe N (j + 1) := by
    unfold countGe
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy, hle⟩
      exact ⟨hy, by omega⟩
    · rintro ⟨hy, hle⟩
      exact ⟨hy, hνpmin y hy hle⟩
  have hGM := countLe_add_countGe_succ M j
  have hGN := countLe_add_countGe_succ N j
  rcases lt_trichotomy (countLe N j) (countLe M j) with hgt | heq | hlt
  · -- more elements of `M` than of `N` in `[0, j]`
    exact sparseBound_of_interval_of_upper ih hs hint hνpN (by omega) h1M
      (by have := le_max_left b (c - νp); omega) (by omega)
  · -- equally many
    obtain ⟨μ, hμM, hμj, hμmax⟩ : ∃ μ ∈ M, μ ≤ j ∧ ∀ x ∈ M, x ≤ j → x ≤ μ := by
      have hne : (M.filter fun x => x ≤ j).Nonempty :=
        ⟨0, mem_filter.mpr ⟨hn.zero_left, Nat.zero_le _⟩⟩
      exact ⟨_, (mem_filter.mp (max'_mem _ hne)).1, (mem_filter.mp (max'_mem _ hne)).2,
        fun x hx hxj => le_max' _ _ (mem_filter.mpr ⟨hx, hxj⟩)⟩
    obtain ⟨ν, hνN, hνj, hνmax⟩ : ∃ ν ∈ N, ν ≤ j ∧ ∀ y ∈ N, y ≤ j → y ≤ ν := by
      have hne : (N.filter fun y => y ≤ j).Nonempty :=
        ⟨0, mem_filter.mpr ⟨hn.zero_right, Nat.zero_le _⟩⟩
      exact ⟨_, (mem_filter.mp (max'_mem _ hne)).1, (mem_filter.mp (max'_mem _ hne)).2,
        fun y hy hyj => le_max' _ _ (mem_filter.mpr ⟨hy, hyj⟩)⟩
    have hcμ : countLe M μ = countLe M j := by
      unfold countLe
      congr 1
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hx, hle⟩
        exact ⟨hx, by omega⟩
      · rintro ⟨hx, hle⟩
        exact ⟨hx, hμmax x hx hle⟩
    have hcν : countLe N ν = countLe N j := by
      unfold countLe
      congr 1
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨hy, hle⟩
        exact ⟨hy, by omega⟩
      · rintro ⟨hy, hle⟩
        exact ⟨hy, hνmax y hy hle⟩
    have hGμ := countLe_add_countGe_of_mem hμM
    have hGν := countLe_add_countGe_of_mem hνN
    have hE := ih.upper hn hμM hνN (by omega)
      (by have := le_max_left (b - μ) (c - ν); omega)
      (fun d hd _ => by
        have h1 := hd b hn.max_left (by omega)
        have h2 := hd (b - 1) hbM (by omega)
        have h3 := Nat.dvd_sub h1 h2
        have e : b - μ - (b - 1 - μ) = 1 := by omega
        rw [e] at h3
        exact Nat.dvd_one.mp h3)
    have hgapM : ∀ x ∈ M, μ < x → μp ≤ x := fun x hx hlt => hμpmin x hx (by
      by_contra h
      have := hμmax x hx (by omega)
      omega)
    have hgapN : ∀ y ∈ N, ν < y → νp ≤ y := fun y hy hlt => hνpmin y hy (by
      by_contra h
      have := hνmax y hy (by omega)
      omega)
    rcases le_total (μp + ν) (μ + νp) with hle | hle
    · have hF := card_upper_add_interval_le (μ := μ) hint hνN hμpM (by omega) hgapM
        (fun y hy hlt => by have := hgapN y hy hlt; omega)
      unfold SparseBound
      omega
    · have hF := card_upper_add_interval_le (M := N) (N := M) (μ := ν) (ν := μ) (μp := νp)
        (j := j) (fun s hs' => by rw [add_comm]; exact hint s hs') hμM hνpN (by omega) hgapN
        (fun x hx hlt => by have := hgapM x hx hlt; omega)
      rw [add_comm (N.filter _) (M.filter _), add_comm N M] at hF
      unfold SparseBound
      omega
  · -- more elements of `N` than of `M` in `[0, j]`
    by_cases hsz : N.card + countGe M μp ≤ max c (b - μp) + 2
    · exact (sparseBound_of_interval_of_upper (M := N) (N := M) (by rw [add_comm]; exact ih)
        hs.symm (fun s hs' => by rw [add_comm]; exact hint s hs') hμpM (by omega) h1N hsz
        (by omega)).symm
    · -- Steinig (3.55): pass to the reflected sets
      obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ + 3 = N.card + countGe M μp :=
        ⟨N.card + countGe M μp - 3, by omega⟩
      have hcs : c ≤ s₁ := by
        have := le_max_left c (b - μp)
        omega
      have hbs : b - μp ≤ s₁ := by
        have := le_max_right c (b - μp)
        omega
      have hR1 := countGe_le_countLe_reflect hn.le_left s₁
      have hR2 := countGe_le_countLe_reflect hn.le_right s₁
      have hA1 := countGe_anti M (show b - s₁ ≤ μp by omega)
      have hA2 : countGe N (c - s₁) = N.card := by
        rw [show c - s₁ = 0 by omega, countGe_zero]
      have hΦs : s₁ + 3 ≤ countLe (reflect M b) s₁ + countLe (reflect N c) s₁ := by omega
      have hs' := hs.reflect
      have hcards : (reflect M b).card + (reflect N c).card = 2 * M.card := by
        rw [card_reflect hn.le_left, card_reflect hn.le_right]
        omega
      have ih' : BoundBelow ((reflect M b).card + (reflect N c).card) := by
        rw [card_reflect hn.le_left, card_reflect hn.le_right]
        exact ih
      obtain ⟨j', hj'1, hj'min⟩ := exists_first_deficit hs'.norm
      refine SparseBound.of_reflect hn ?_
      by_cases hjs : j' + 1 < s₁
      · obtain ⟨r, hr0, -, hr1, hr2, hr3⟩ :=
          exists_crossing (M := reflect M b) (N := reflect N c) hjs (by omega) hΦs
        exact sparseBound_of_crossing ih' hs' (by omega) hr1 hr2 hr3
      · have hne : s₁ ≠ j' + 1 := by
          rintro rfl
          omega
        have hint' : ∀ s ≤ j', s ∈ reflect M b + reflect N c := fun s hs'' =>
          mem_add_of_countLe (hj'min s hs'')
        by_cases hlow' : 2 * M.card ≤ j' + 4
        · exact sparseBound_of_low_interval hs' (by omega) fun s hs'' => hint' s (by omega)
        · have hm1 := countLe_mono (reflect M b) (Nat.le_add_right j' 1)
          have hm2 := countLe_mono (reflect N c) (Nat.le_add_right j' 1)
          exact sparseBound_of_interval_of_max_le hs'.norm hint' (by omega) (by omega)
            (by omega)

/-! ### The theorem -/

private theorem sparseBound_step (ih : BoundBelow (M.card + N.card))
    (hs : IsSparsePair M N b c) : SparseBound M N := by
  have hn := hs.norm
  by_cases hsmall : min M.card N.card ≤ 2
  · exact sparseBound_of_min_le_two ⟨0, hn.zero_left⟩ ⟨0, hn.zero_right⟩ hsmall
  have hm : 3 ≤ M.card := by omega
  have hnc : 3 ≤ N.card := by omega
  by_cases hI : (∀ x ∈ M, x ≠ b → x + 5 ≤ M.card + N.card) ∧
      (∀ y ∈ N, y ≠ c → y + 5 ≤ M.card + N.card)
  · exact sparseBound_of_second_small ih hs hm hnc hI.1 hI.2
  have hcM := card_reflect hn.le_left
  have hcN := card_reflect hn.le_right
  have ih' : BoundBelow ((reflect M b).card + (reflect N c).card) := by
    rw [hcM, hcN]
    exact ih
  have hs' := hs.reflect
  by_cases hI' : (∀ x ∈ M, x ≠ 0 → b - x + 5 ≤ M.card + N.card) ∧
      (∀ y ∈ N, y ≠ 0 → c - y + 5 ≤ M.card + N.card)
  · refine SparseBound.of_reflect hn
      (sparseBound_of_second_small ih' hs' (by omega) (by omega) ?_ ?_)
    · intro x hx hxb
      rw [hcM, hcN]
      obtain ⟨hxle, hxM⟩ := (mem_reflect hn.le_left).mp hx
      have := hI'.1 (b - x) hxM (by omega)
      omega
    · intro y hy hyc
      rw [hcM, hcN]
      obtain ⟨hyle, hyN⟩ := (mem_reflect hn.le_right).mp hy
      have := hI'.2 (c - y) hyN (by omega)
      omega
  have hII : (∃ x ∈ M, x ≠ b ∧ M.card + N.card ≤ x + 4) ∨
      (∃ y ∈ N, y ≠ c ∧ M.card + N.card ≤ y + 4) := by
    by_contra hcon
    push Not at hcon
    exact hI ⟨fun x hx hxb => by have := hcon.1 x hx hxb; omega,
      fun y hy hyc => by have := hcon.2 y hy hyc; omega⟩
  have h330 : (∃ x ∈ M, x ≠ 0 ∧ M.card + N.card ≤ b - x + 4) ∨
      (∃ y ∈ N, y ≠ 0 ∧ M.card + N.card ≤ c - y + 4) := by
    by_contra hcon
    push Not at hcon
    exact hI' ⟨fun x hx hx0 => by have := hcon.1 x hx hx0; omega,
      fun y hy hy0 => by have := hcon.2 y hy hy0; omega⟩
  by_cases h1 : 1 ∈ M ∧ 1 ∈ N
  swap
  · exact sparseBound_of_one_notMem ih hs hm hnc h330 (not_and_or.mp h1)
  by_cases h1' : b - 1 ∈ M ∧ c - 1 ∈ N
  swap
  · refine SparseBound.of_reflect hn
      (sparseBound_of_one_notMem ih' hs' (by omega) (by omega) ?_ ?_)
    · rw [hcM, hcN]
      rcases hII with ⟨x, hx, hxb, hle⟩ | ⟨y, hy, hyc, hle⟩
      · have := hn.le_left x hx
        exact Or.inl ⟨b - x, sub_mem_reflect hx, by omega, by omega⟩
      · have := hn.le_right y hy
        exact Or.inr ⟨c - y, sub_mem_reflect hy, by omega, by omega⟩
    · rcases not_and_or.mp h1' with h | h
      · exact Or.inl fun hmem => h ((mem_reflect hn.le_left).mp hmem).2
      · exact Or.inr fun hmem => h ((mem_reflect hn.le_right).mp hmem).2
  rcases lt_trichotomy M.card N.card with hlt | heq | hgt
  · exact sparseBound_of_card_lt ih hs hlt h1.1 h1'.2 (by omega)
  · rcases le_total c b with hcb | hbc
    · exact sparseBound_of_card_eq ih hs hm heq hcb h1.1 h1.2 h1'.1 h1'.2
    · exact (sparseBound_of_card_eq (by rw [add_comm]; exact ih) hs.symm hnc heq.symm hbc
        h1.2 h1.1 h1'.2 h1'.1).symm
  · exact (sparseBound_of_card_lt (by rw [add_comm]; exact ih) hs.symm hgt h1.2 h1'.1
      (by omega)).symm

theorem sparseBound_of_isSparsePair (hs : IsSparsePair M N b c) : SparseBound M N := by
  suffices h : ∀ k, BoundBelow k from
    h (M.card + N.card + 1) M N b c (Nat.lt_succ_self _) hs
  intro k
  induction k with
  | zero => exact fun _ _ _ _ h _ => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro M N b c hlt hs
    exact sparseBound_step (fun M' N' b' c' hlt' hs' => ih M' N' b' c' (by omega) hs') hs

/-- **Freiman's theorem for two sparse sets** (Steinig 1999, Theorem XI). Let `M`, `N` be
finite sets of naturals that contain `0`, with largest elements `b` and `c`. If
`|M| + |N| ≤ max b c + 2` and no `d ≠ 1` divides all elements of `M` and of `N`, then
`|M| + |N| + min(|M|, |N|) ≤ |M + N| + 3`. -/
theorem card_add_ge_of_sparse {M N : Finset ℕ} {b c : ℕ}
    (h0M : 0 ∈ M) (h0N : 0 ∈ N) (hbM : b ∈ M) (hcN : c ∈ N)
    (hMb : ∀ x ∈ M, x ≤ b) (hNc : ∀ y ∈ N, y ≤ c)
    (hsize : M.card + N.card ≤ max b c + 2)
    (hcop : ∀ d, (∀ x ∈ M, d ∣ x) → (∀ y ∈ N, d ∣ y) → d = 1) :
    M.card + N.card + min M.card N.card ≤ (M + N).card + 3 :=
  sparseBound_of_isSparsePair ⟨⟨h0M, h0N, hbM, hcN, hMb, hNc⟩, hsize, hcop⟩

end ClassicalSchur.Freiman
