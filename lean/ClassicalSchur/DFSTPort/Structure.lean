/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.DFSTPort.OneSet
import ClassicalSchur.Basic

/-!
# Structure of dense sum-free sets

A finite nonempty sum-free set A of positive integers with
`2 * max A + 4 < 5 * |A|` consists of odd numbers or has `|A| ≤ min A`.
This file retains the difference-count proof from the private development,
following Deshouillers–Freiman–Sós–Temkin, Astérisque 258 (1999).
-/

namespace ClassicalSchur

def OddOrCardLeMin (a b d : ℕ) : Prop :=
  ∀ (A : Finset ℕ) (hA : A.Nonempty), (∀ x ∈ A, 0 < x) → SumFree (A : Set ℕ) →
    a * A.max' hA + b < d * A.card → (∀ x ∈ A, x % 2 = 1) ∨ A.card ≤ A.min' hA

/-- The part of Deshouillers–Freiman–Sós–Temkin, Astérisque 258 (1999), Theorem 1.1,
that facts A81 and A83 use: if `|A| > 0.4 max A + 0.8` (that is,
`2 max A + 4 < 5 |A|`), then every element of `A` is odd, or `min A ≥ |A|`.
The paper's second inequality in case (ii) is not included. -/
def DFSTTheorem11 : Prop :=
  OddOrCardLeMin 2 4 5


open Finset Freiman
open scoped Pointwise

section Auxiliary

variable {A : Finset ℕ} {m M : ℕ}

/-! ### Sum-free sets, differences and common divisors -/

/-- A positive difference of two elements of `A ⊆ [m, M]` lies in `[1, M - m]`. -/
private theorem posDiffs_bounds (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M) {d : ℕ}
    (hd : d ∈ posDiffs A) : 1 ≤ d ∧ d + m ≤ M := by
  obtain ⟨x, hx, y, hy, hlt, rfl⟩ := mem_posDiffs.mp hd
  have := hb x hx
  have := hb y hy
  omega

/-- A positive difference of two elements of a sum-free set is not in the set. -/
private theorem notMem_of_mem_posDiffs (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) {d : ℕ}
    (hd : d ∈ posDiffs A) : d ∉ A := by
  obtain ⟨x, hx, y, hy, hlt, rfl⟩ := mem_posDiffs.mp hd
  intro h
  have e : y + (x - y) = x := by omega
  exact hsf y hy (x - y) h (by rw [e]; exact hx)

/-- A sum-free set `B` of positive integers with maximum `K` has `2|B| ≤ K + 1`: the sets
`B \ {K}` and `{K - x : x ∈ B, x < K}` are disjoint subsets of `[1, K - 1]`. -/
private theorem two_mul_card_le_of_sumFree {B : Finset ℕ} {K : ℕ} (hK : K ∈ B)
    (hb : ∀ x ∈ B, 0 < x ∧ x ≤ K) (hsf : ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) :
    2 * B.card ≤ K + 1 := by
  have himg : ((B.erase K).image fun x => K - x).card = (B.erase K).card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    rw [mem_coe, mem_erase] at hx hy
    have hxy' : K - x = K - y := hxy
    have := (hb x hx.2).2
    have := (hb y hy.2).2
    omega
  have h := card_add_card_le_of_disjoint (S := Icc 1 (K - 1)) (E₁ := B.erase K)
    (E₂ := (B.erase K).image fun x => K - x)
    (fun x hx => by
      rw [mem_erase] at hx
      have := hb x hx.2
      exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun z hz => by
      simp only [mem_image, mem_erase] at hz
      obtain ⟨x, ⟨hne, hx⟩, rfl⟩ := hz
      have := hb x hx
      exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun z hz hz' => by
      simp only [mem_image, mem_erase] at hz hz'
      obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hz'
      have := hb x hx
      have e : x + (K - x) = K := by omega
      exact hsf x hx (K - x) hz.2 (by rw [e]; exact hK))
  rw [himg, card_erase_of_mem hK, Nat.card_Icc] at h
  have := card_pos.mpr ⟨K, hK⟩
  have := (hb K hK).1
  omega

/-- A sum-free set `A` of positive even integers with maximum `M` has `4|A| ≤ M + 2`: the
set `{x / 2 : x ∈ A}` is sum-free with maximum `M / 2`. -/
private theorem four_mul_card_le_of_even (hMA : M ∈ A) (hb : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (heven : ∀ x ∈ A, x % 2 = 0) :
    4 * A.card ≤ M + 2 := by
  have himg : (A.image fun x => x / 2).card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    rw [mem_coe] at hx hy
    have hxy' : x / 2 = y / 2 := hxy
    have := heven x hx
    have := heven y hy
    omega
  have h := two_mul_card_le_of_sumFree (B := A.image fun x => x / 2) (K := M / 2)
    (mem_image.mpr ⟨M, hMA, rfl⟩)
    (fun z hz => by
      simp only [mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have := hb x hx
      have := heven x hx
      omega)
    (fun z hz w hw hzw => by
      simp only [mem_image] at hz hw hzw
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨y, hy, rfl⟩ := hw
      obtain ⟨v, hv, hveq⟩ := hzw
      have := heven x hx
      have := heven y hy
      have := heven v hv
      have e : x + y = v := by omega
      exact hsf x hx y hy (by rw [e]; exact hv))
  rw [himg] at h
  omega

/-- If `d` divides `x - m` for all `x` in `A ⊆ [m, M]`, then `|A| ≤ (M - m) / d + 1`: the
map `x ↦ (x - m) / d` is injective on `A`, with values in `[0, (M - m) / d]`. -/
private theorem card_le_div_add_one_of_dvd {d : ℕ} (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M)
    (hd : ∀ x ∈ A, d ∣ x - m) : A.card ≤ (M - m) / d + 1 := by
  have himg : (A.image fun x => (x - m) / d).card = A.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    rw [mem_coe] at hx hy
    have hxy' : (x - m) / d = (y - m) / d := hxy
    have hx' := Nat.div_mul_cancel (hd x hx)
    have hy' := Nat.div_mul_cancel (hd y hy)
    rw [hxy'] at hx'
    have := (hb x hx).1
    have := (hb y hy).1
    omega
  have hsub : (A.image fun x => (x - m) / d) ⊆ range ((M - m) / d + 1) := fun z hz => by
    simp only [mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hxM := (hb x hx).2
    have h : (x - m) / d ≤ (M - m) / d := Nat.div_le_div_right (by omega)
    exact mem_range.mpr (Nat.lt_add_one_of_le h)
  have h := card_le_card hsub
  rw [himg, card_range] at h
  exact h

/-! ### The five parts of `A` -/

/-- The elements of `A` in the top block `(M - m, M]`. -/
private def topPart (A : Finset ℕ) (m M : ℕ) : Finset ℕ :=
  A.filter fun x => M < x + m

/-- The elements of `A` in the block `(M - 2m, M - m]`. -/
private def midPart (A : Finset ℕ) (m M : ℕ) : Finset ℕ :=
  A.filter fun x => x + m ≤ M ∧ M < x + 2 * m

/-- The elements `x` of `A` with `M - m < 2x ≤ M`. -/
private def halfPart (A : Finset ℕ) (m M : ℕ) : Finset ℕ :=
  A.filter fun x => M < 2 * x + m ∧ 2 * x ≤ M

/-- The elements `x` of `A` with `2x + m ≤ M`. -/
private def lowPart (A : Finset ℕ) (m M : ℕ) : Finset ℕ :=
  A.filter fun x => 2 * x + m ≤ M

/-- The elements `x` of `A` with `M < 2x` and `x + 2m ≤ M`. -/
private def upperPart (A : Finset ℕ) (m M : ℕ) : Finset ℕ :=
  A.filter fun x => M < 2 * x ∧ x + 2 * m ≤ M

/-- `x` is in `topPart A m M` exactly when `x ∈ A` and `M < x + m`. -/
private theorem mem_topPart {x : ℕ} : x ∈ topPart A m M ↔ x ∈ A ∧ M < x + m := by
  simp only [topPart, mem_filter]

/-- `x` is in `midPart A m M` exactly when `x ∈ A` and `x + m ≤ M < x + 2m`. -/
private theorem mem_midPart {x : ℕ} :
    x ∈ midPart A m M ↔ x ∈ A ∧ x + m ≤ M ∧ M < x + 2 * m := by
  simp only [midPart, mem_filter]

/-- `x` is in `halfPart A m M` exactly when `x ∈ A` and `M - m < 2x ≤ M`. -/
private theorem mem_halfPart {x : ℕ} :
    x ∈ halfPart A m M ↔ x ∈ A ∧ M < 2 * x + m ∧ 2 * x ≤ M := by
  simp only [halfPart, mem_filter]

/-- `x` is in `lowPart A m M` exactly when `x ∈ A` and `2x + m ≤ M`. -/
private theorem mem_lowPart {x : ℕ} : x ∈ lowPart A m M ↔ x ∈ A ∧ 2 * x + m ≤ M := by
  simp only [lowPart, mem_filter]

/-- `x` is in `upperPart A m M` exactly when `x ∈ A`, `M < 2x` and `x + 2m ≤ M`. -/
private theorem mem_upperPart {x : ℕ} :
    x ∈ upperPart A m M ↔ x ∈ A ∧ M < 2 * x ∧ x + 2 * m ≤ M := by
  simp only [upperPart, mem_filter]

/-- The top part of `A ⊆ [m, M]` lies in the top block `(M - m, M]`. -/
private theorem topPart_subset (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M) :
    topPart A m M ⊆ Ioc (M - m) M := fun x hx => by
  rw [mem_topPart] at hx
  have := hb x hx.1
  exact mem_Ioc.mpr ⟨by omega, this.2⟩

/-- **(C3), first part.** The top block `(M - m, M]` has at most `m` elements of `A`. -/
private theorem card_topPart_le (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M) :
    (topPart A m M).card ≤ m := by
  have h := card_le_card (topPart_subset hb)
  rw [Nat.card_Ioc] at h
  omega

/-- **(C3), second part.** Let `A ⊆ [m, M]` be sum-free with `m ∈ A`, `m > 0`. The union
of `A` and the top block `(M - m, M]` is disjoint from the set `D` of positive differences
of `A`, and both lie in `[1, M]`. So `|A| + |D| + m ≤ M + |A ∩ (M - m, M]|`. -/
private theorem card_add_card_posDiffs_add_le (hmA : m ∈ A)
    (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M) (hm : 0 < m) (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) :
    A.card + (posDiffs A).card + m ≤ M + (topPart A m M).card := by
  have hmM := (hb m hmA).2
  have h1 := card_add_card_le_of_disjoint (S := Icc 1 M) (E₁ := A ∪ Ioc (M - m) M)
    (E₂ := posDiffs A)
    (fun x hx => by
      rw [mem_union, mem_Ioc] at hx
      rw [mem_Icc]
      rcases hx with hx | hx
      · have := hb x hx
        omega
      · omega)
    (fun d hd => by
      have := posDiffs_bounds hb hd
      rw [mem_Icc]
      omega)
    (fun x hx hd => by
      have := posDiffs_bounds hb hd
      rw [mem_union, mem_Ioc] at hx
      rcases hx with hx | hx
      · exact notMem_of_mem_posDiffs hsf hd hx
      · omega)
  have h2 := card_union_add_card_inter A (Ioc (M - m) M)
  have h3 : (A ∩ Ioc (M - m) M).card ≤ (topPart A m M).card :=
    card_le_card fun x hx => by
      rw [mem_inter, mem_Ioc] at hx
      exact mem_topPart.mpr ⟨hx.1, by omega⟩
  rw [Nat.card_Icc] at h1
  rw [Nat.card_Ioc] at h2
  omega

/-- **(C4).** Let `A ⊆ [m, M]` be sum-free with `m ∈ A`. The map `x ↦ x + m` sends the
elements of `A` in `(M - 2m, M - m]` into the top block `(M - m, M]`, outside `A`. So
`|A ∩ (M - 2m, M - m]| + |A ∩ (M - m, M]| ≤ m`. -/
private theorem card_midPart_add_card_topPart_le (hmA : m ∈ A)
    (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M) (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) :
    (midPart A m M).card + (topPart A m M).card ≤ m := by
  have himg : ((midPart A m M).image fun x => x + m).card = (midPart A m M).card :=
    card_image_of_injective _ fun x y h => by
      have h' : x + m = y + m := h
      omega
  have h := card_add_card_le_of_disjoint (S := Ioc (M - m) M)
    (E₁ := (midPart A m M).image fun x => x + m) (E₂ := topPart A m M)
    (fun z hz => by
      simp only [mem_image, mem_midPart] at hz
      obtain ⟨x, ⟨-, h1, h2⟩, rfl⟩ := hz
      exact mem_Ioc.mpr ⟨by omega, h1⟩)
    (topPart_subset hb)
    (fun z hz hz' => by
      simp only [mem_image, mem_midPart] at hz
      obtain ⟨x, ⟨hx, -, -⟩, rfl⟩ := hz
      exact hsf x hx m hmA (mem_topPart.mp hz').1)
  rw [himg, Nat.card_Ioc] at h
  omega

/-- **(C5).** Let `A ⊆ [m, M]` be sum-free and `B = {x ∈ A : M - m < 2x ≤ M}`. The sumset
`B + B` lies in the top block `(M - m, M]`, outside `A`, and has at least `2|B| - 1`
elements when `B` is nonempty. So `2|B| + |A ∩ (M - m, M]| ≤ m + 1`. -/
private theorem two_mul_card_halfPart_add_card_topPart_le (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M)
    (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) :
    2 * (halfPart A m M).card + (topPart A m M).card ≤ m + 1 := by
  have hT := card_topPart_le hb
  rcases (halfPart A m M).eq_empty_or_nonempty with he | hne
  · rw [he, card_empty]
    omega
  · have h1 := card_add_card_le_card_add_add_one hne hne
    have h2 := card_add_card_le_of_disjoint (S := Ioc (M - m) M)
      (E₁ := halfPart A m M + halfPart A m M) (E₂ := topPart A m M)
      (fun z hz => by
        rw [mem_add] at hz
        obtain ⟨x, hx, y, hy, rfl⟩ := hz
        rw [mem_halfPart] at hx hy
        have := hb x hx.1
        have := hb y hy.1
        exact mem_Ioc.mpr ⟨by omega, by omega⟩)
      (topPart_subset hb)
      (fun z hz hz' => by
        rw [mem_add] at hz
        obtain ⟨x, hx, y, hy, rfl⟩ := hz
        exact hsf x (mem_halfPart.mp hx).1 y (mem_halfPart.mp hy).1 (mem_topPart.mp hz').1)
    rw [Nat.card_Ioc] at h2
    omega

/-- **(C6).** Let `A ⊆ [m, M]` be sum-free with `m ∈ A` and `3m ≤ M ≤ 5m`. The set
`{x ∈ A : 2x + m ≤ M}` and the translate by `-m` of `{x ∈ A : M < 2x, x + 2m ≤ M}` are
disjoint subsets of `[m, (M - m) / 2]`. So the two sets have at most
`(M - m) / 2 + 1 - m` elements in total. -/
private theorem card_lowPart_add_card_upperPart_le (hmA : m ∈ A)
    (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M) (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (h3 : 3 * m ≤ M)
    (h5 : M ≤ 5 * m) :
    (lowPart A m M).card + (upperPart A m M).card + m ≤ (M - m) / 2 + 1 := by
  have himg : ((upperPart A m M).image fun x => x - m).card = (upperPart A m M).card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    rw [mem_coe, mem_upperPart] at hx hy
    have hxy' : x - m = y - m := hxy
    have := (hb x hx.1).1
    have := (hb y hy.1).1
    omega
  have h := card_add_card_le_of_disjoint (S := Icc m ((M - m) / 2)) (E₁ := lowPart A m M)
    (E₂ := (upperPart A m M).image fun x => x - m)
    (fun x hx => by
      rw [mem_lowPart] at hx
      have := (hb x hx.1).1
      exact mem_Icc.mpr ⟨this, by omega⟩)
    (fun z hz => by
      simp only [mem_image, mem_upperPart] at hz
      obtain ⟨x, ⟨-, h1, h2⟩, rfl⟩ := hz
      exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun z hz hz' => by
      simp only [mem_image, mem_upperPart] at hz'
      obtain ⟨x, ⟨hx, -, -⟩, rfl⟩ := hz'
      have hmx := (hb x hx).1
      have e : x - m + m = x := by omega
      exact hsf (x - m) (mem_lowPart.mp hz).1 m hmA (by rw [e]; exact hx))
  rw [himg, Nat.card_Icc] at h
  omega

/-- Every element of `A` lies in one of the five parts, so `|A|` is at most the sum of
their cardinalities. -/
private theorem card_le_card_parts (A : Finset ℕ) (m M : ℕ) :
    A.card ≤ (lowPart A m M).card + (upperPart A m M).card + (halfPart A m M).card +
      (midPart A m M).card + (topPart A m M).card := by
  have hsub : A ⊆ lowPart A m M ∪ upperPart A m M ∪ halfPart A m M ∪ midPart A m M ∪
      topPart A m M := fun x hx => by
    simp only [mem_union, mem_lowPart, mem_upperPart, mem_halfPart, mem_midPart,
      mem_topPart, hx, true_and]
    omega
  have h0 := card_le_card hsub
  have h1 := card_union_le
    (lowPart A m M ∪ upperPart A m M ∪ halfPart A m M ∪ midPart A m M) (topPart A m M)
  have h2 := card_union_le
    (lowPart A m M ∪ upperPart A m M ∪ halfPart A m M) (midPart A m M)
  have h3 := card_union_le (lowPart A m M ∪ upperPart A m M) (halfPart A m M)
  have h4 := card_union_le (lowPart A m M) (upperPart A m M)
  omega

/-- Let `A ⊆ [m, M]` be sum-free with `m ∈ A`. If `|A| > m`, then `3m ≤ M`: otherwise
every element of `A` lies in `(M - 2m, M]`, which has at most `m` elements of `A` by
(C4). -/
private theorem three_mul_le_of_lt_card (hmA : m ∈ A) (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M)
    (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (ha : m < A.card) : 3 * m ≤ M := by
  by_contra hlt
  have hsub : A ⊆ midPart A m M ∪ topPart A m M := fun x hx => by
    have := hb x hx
    simp only [mem_union, mem_midPart, mem_topPart, hx, true_and]
    omega
  have h1 := card_le_card hsub
  have h2 := card_union_le (midPart A m M) (topPart A m M)
  have h3 := card_midPart_add_card_topPart_le hmA hb hsf
  omega

/-! ### The two cases -/

/-- **The case without a common divisor.** Let `A ⊆ [m, M]` be sum-free with `m ∈ A`,
`m > 0` and `2M + 4 < 5|A|`, and let `D` be the set of positive differences of `A`. If the
sparse bound (`2|A| ≤ M - m + 2` gives `3|A| ≤ 2|D| + 4`) and the dense bound
(`M - m + 3 ≤ 2|A|` gives `M - m + |A| ≤ 2|D| + 1`) hold for `A`, then `|A| ≤ m`. -/
private theorem card_le_min_of_differenceBounds (hmA : m ∈ A)
    (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M) (hm : 0 < m) (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A)
    (hlt : 2 * M + 4 < 5 * A.card)
    (hdense : M - m + 3 ≤ 2 * A.card → M - m + A.card ≤ 2 * (posDiffs A).card + 1)
    (hsparse : 2 * A.card ≤ M - m + 2 → 3 * A.card ≤ 2 * (posDiffs A).card + 4) :
    A.card ≤ m := by
  by_contra hcon
  have hmM := (hb m hmA).2
  have hDT := card_add_card_posDiffs_add_le hmA hb hm hsf
  have hT := card_topPart_le hb
  have hL : M - m + 3 ≤ 2 * A.card := by
    by_contra h
    have := hsparse (by omega)
    omega
  have hdn := hdense hL
  have hC4 := card_midPart_add_card_topPart_le hmA hb hsf
  have hC5 := two_mul_card_halfPart_add_card_topPart_le hb hsf
  have h3 := three_mul_le_of_lt_card hmA hb hsf (by omega)
  have hC6 := card_lowPart_add_card_upperPart_le hmA hb hsf h3 (by omega)
  have hcov := card_le_card_parts A m M
  omega

/-- **Both cases, for given bounds `m ≤ x ≤ M` with `m, M ∈ A`.** Let `A` be sum-free with
`m > 0` and `2M + 4 < 5|A|`. If the dense and the sparse difference bound hold for `A`
(the sparse one when no `d ≠ 1` divides all `x - m`), then every element of `A` is odd or
`|A| ≤ m`. -/
private theorem odd_or_card_le_of_differenceBounds (hmA : m ∈ A) (hMA : M ∈ A)
    (hb : ∀ x ∈ A, m ≤ x ∧ x ≤ M) (hm : 0 < m) (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A)
    (hlt : 2 * M + 4 < 5 * A.card)
    (hdense : M - m + 3 ≤ 2 * A.card → M - m + A.card ≤ 2 * (posDiffs A).card + 1)
    (hsparse : (∀ d, (∀ x ∈ A, d ∣ x - m) → d = 1) → 2 * A.card ≤ M - m + 2 →
      3 * A.card ≤ 2 * (posDiffs A).card + 4) :
    (∀ x ∈ A, x % 2 = 1) ∨ A.card ≤ m := by
  by_cases hcop : ∀ d, (∀ x ∈ A, d ∣ x - m) → d = 1
  · exact Or.inr (card_le_min_of_differenceBounds hmA hb hm hsf hlt hdense (hsparse hcop))
  · obtain ⟨d, hd, hd1⟩ : ∃ d, (∀ x ∈ A, d ∣ x - m) ∧ d ≠ 1 := by
      by_contra h
      exact hcop fun d hd => not_not.mp fun hd1 => h ⟨d, hd, hd1⟩
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · -- `d = 0`: `A = {m}`.
      refine Or.inr ?_
      have hsub : A ⊆ {m} := fun x hx => by
        have h0 : x - m = 0 := Nat.eq_zero_of_zero_dvd (hd0 ▸ hd x hx)
        have := (hb x hx).1
        exact mem_singleton.mpr (by omega)
      have h := card_le_card hsub
      rw [card_singleton] at h
      omega
    · by_cases hd2 : d = 2
      · -- `d = 2`: every element has the parity of `m`.
        subst hd2
        rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
        · exfalso
          have h4 := four_mul_card_le_of_even hMA
            (fun x hx => ⟨lt_of_lt_of_le hm (hb x hx).1, (hb x hx).2⟩) hsf
            (fun x hx => by
              have := hd x hx
              have := (hb x hx).1
              omega)
          omega
        · refine Or.inl fun x hx => ?_
          have := hd x hx
          have := (hb x hx).1
          omega
      · -- `d ≥ 3`: `3|A| ≤ M - m + 3`.
        exfalso
        have hmM := (hb m hmA).2
        have hcard := card_le_div_add_one_of_dvd hb hd
        have hdiv : (M - m) / d ≤ (M - m) / 3 :=
          Nat.div_le_div_left (show 3 ≤ d by omega) (by omega)
        omega

end Auxiliary

/-! ### The structure theorem -/

/-- **Odd or large minimum, from the two difference bounds.** Suppose that for every
finite set `A` of non-negative integers with minimum `lo`, maximum `hi` and set `D` of
positive differences:

* (dense) if `hi - lo + 3 ≤ 2|A|`, then `hi - lo + |A| ≤ 2|D| + 1`;
* (sparse) if no `d ≠ 1` divides `x - lo` for all `x ∈ A` and `2|A| ≤ hi - lo + 2`, then
  `3|A| ≤ 2|D| + 4`.

Then every finite nonempty sum-free set `A` of positive integers with
`2 max A + 4 < 5|A|` has only odd elements or has `|A| ≤ min A`. -/
theorem oddOrCardLeMin_of_differenceBounds
    (hdense : ∀ (A : Finset ℕ) (lo hi : ℕ), lo ∈ A → hi ∈ A → (∀ x ∈ A, lo ≤ x ∧ x ≤ hi) →
      hi - lo + 3 ≤ 2 * A.card → hi - lo + A.card ≤ 2 * (Freiman.posDiffs A).card + 1)
    (hsparse : ∀ (A : Finset ℕ) (lo hi : ℕ), lo ∈ A → hi ∈ A → (∀ x ∈ A, lo ≤ x ∧ x ≤ hi) →
      (∀ d, (∀ x ∈ A, d ∣ x - lo) → d = 1) → 2 * A.card ≤ hi - lo + 2 →
      3 * A.card ≤ 2 * (Freiman.posDiffs A).card + 4) :
    OddOrCardLeMin 2 4 5 := by
  intro A hA hpos hsf hlt
  have hmA := A.min'_mem hA
  have hMA := A.max'_mem hA
  have hb : ∀ x ∈ A, A.min' hA ≤ x ∧ x ≤ A.max' hA := fun x hx =>
    ⟨A.min'_le x hx, A.le_max' x hx⟩
  exact odd_or_card_le_of_differenceBounds hmA hMA hb (hpos _ hmA)
    (fun x hx y hy h => hsf x (mem_coe.mpr hx) y (mem_coe.mpr hy) (mem_coe.mpr h)) hlt
    (hdense A _ _ hmA hMA hb) (hsparse A _ _ hmA hMA hb)

/-! ### Results without the premise on sum-free sets -/

/-- **Odd or large minimum above `0.4 max A + 0.8`.** Every finite nonempty sum-free set
`A` of positive integers with `2 max A + 4 < 5|A|` has only odd elements or has
`|A| ≤ min A`. This is the stated part of Deshouillers–Freiman–Sós–Temkin,
Astérisque 258 (1999), Theorem 1.1. -/
theorem dfstTheorem11 : DFSTTheorem11 :=
  oddOrCardLeMin_of_differenceBounds Freiman.card_posDiffs_ge_of_dense
    Freiman.card_posDiffs_ge_of_sparse


end ClassicalSchur
