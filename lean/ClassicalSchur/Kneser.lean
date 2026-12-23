/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Kneser's Addition Theorem for Finite Abelian Groups

Proves Kneser's addition theorem for arbitrary finite additive abelian groups `G`:
for nonempty finite subsets `A, B ⊆ G`, letting `K = stabilizer (A + B)` be the
subgroup `{g : G | g +ᵥ (A + B) = A + B}`,

  `#(A + B) + #K ≥ #(A + K) + #(B + K)`

(and in particular `#(A + B) + #K ≥ #A + #B`).

The proof is a self-contained formalization of DeVos's short induction on
`#(A + B) + #A` using quotient reduction, translation to `0 < #(A ∩ B) < #A`,
minimal-stabilizer convergents, and the two-coset `H₁ ∩ H₂` descent.

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

open Finset
open scoped Pointwise

namespace ClassicalSchur

section Stabilizer

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma zero_vadd_finset' (S : Finset G) : (0 : G) +ᵥ S = S := by
  ext x; simp [Finset.mem_vadd_finset]

private lemma add_vadd_finset' (a b : G) (S : Finset G) :
    (a + b) +ᵥ S = a +ᵥ (b +ᵥ S) := by
  ext x
  simp only [Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨b + s, ⟨s, hs, rfl⟩, (add_assoc a b s).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, add_assoc a b s⟩

private lemma card_vadd_finset' (g : G) (S : Finset G) : (g +ᵥ S).card = S.card := by
  have h : g +ᵥ S = S.image (fun x => g + x) := by
    ext x
    simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
  rw [h, Finset.card_image_of_injective _ (add_right_injective g)]

/-- The additive stabilizer of a finite subset `S ⊆ G`, as an `AddSubgroup G`. -/
def finsetStab (S : Finset G) : AddSubgroup G where
  carrier := {g : G | g +ᵥ S = S}
  zero_mem' := zero_vadd_finset' S
  add_mem' {a b} ha hb := by
    show (a + b) +ᵥ S = S
    rw [add_vadd_finset', hb, ha]
  neg_mem' {a} ha := by
    show (-a) +ᵥ S = S
    calc (-a) +ᵥ S = (-a) +ᵥ (a +ᵥ S) := by rw [ha]
      _ = ((-a) + a) +ᵥ S := (add_vadd_finset' (-a) a S).symm
      _ = S := by rw [neg_add_cancel, zero_vadd_finset']

lemma mem_finsetStab {S : Finset G} {g : G} :
    g ∈ finsetStab S ↔ g +ᵥ S = S := Iff.rfl

variable [Fintype G]

/-- The finite set of elements of an `AddSubgroup G`. -/
noncomputable def subFinset (H : AddSubgroup G) : Finset G :=
  by classical exact (H : Set G).toFinset

omit [DecidableEq G] in
lemma mem_subFinset {H : AddSubgroup G} {g : G} :
    g ∈ subFinset H ↔ g ∈ H := by
  classical simp [subFinset]

omit [DecidableEq G] in
lemma zero_mem_subFinset (H : AddSubgroup G) : (0 : G) ∈ subFinset H := by
  rw [mem_subFinset]; exact H.zero_mem

omit [DecidableEq G] in
lemma subFinset_nonempty (H : AddSubgroup G) : (subFinset H).Nonempty :=
  ⟨0, zero_mem_subFinset H⟩

omit [DecidableEq G] in
lemma card_subFinset_pos (H : AddSubgroup G) : 0 < (subFinset H).card :=
  Finset.card_pos.mpr (subFinset_nonempty H)

omit [DecidableEq G] in
lemma subFinset_mono {H₁ H₂ : AddSubgroup G} (h : H₁ ≤ H₂) :
    subFinset H₁ ⊆ subFinset H₂ := by
  intro x hx
  rw [mem_subFinset] at hx ⊢
  exact h hx

lemma subFinset_inf (H₁ H₂ : AddSubgroup G) :
    subFinset (H₁ ⊓ H₂) = subFinset H₁ ∩ subFinset H₂ := by
  ext x
  simp [mem_subFinset]

omit [DecidableEq G] in
lemma card_subFinset_lt_of_lt {H₁ H₂ : AddSubgroup G} (h : H₁ < H₂) :
    (subFinset H₁).card < (subFinset H₂).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨subFinset_mono h.le, ?_⟩
  intro heq
  apply h.ne
  ext x
  have := Finset.ext_iff.mp heq x
  simpa [mem_subFinset] using this

lemma add_subFinset_eq_self {S : Finset G} {H : AddSubgroup G}
    (hH : H ≤ finsetStab S) : S + subFinset H = S := by
  ext x
  simp only [Finset.mem_add, mem_subFinset]
  constructor
  · rintro ⟨s, hs, h, hh, rfl⟩
    have hstab : h +ᵥ S = S := hH hh
    have : h + s ∈ h +ᵥ S := Finset.vadd_mem_vadd_finset hs
    rw [hstab, add_comm] at this
    exact this
  · intro hx
    exact ⟨x, hx, 0, H.zero_mem, add_zero x⟩

lemma le_finsetStab_iff {S : Finset G} {H : AddSubgroup G} :
    H ≤ finsetStab S ↔ S + subFinset H = S := by
  constructor
  · exact add_subFinset_eq_self
  · intro hEq g hg
    ext x
    constructor
    · intro hx
      rw [Finset.mem_vadd_finset] at hx
      rcases hx with ⟨s, hs, rfl⟩
      rw [← hEq]
      exact Finset.mem_add.mpr ⟨s, hs, g, mem_subFinset.mpr hg, add_comm s g⟩
    · intro hx
      rw [Finset.mem_vadd_finset]
      refine ⟨(-g) + x, ?_, by simp⟩
      rw [← hEq]
      exact Finset.mem_add.mpr ⟨x, hx, -g, mem_subFinset.mpr (H.neg_mem hg), add_comm x (-g)⟩

lemma subset_add_subFinset (S : Finset G) (H : AddSubgroup G) :
    S ⊆ S + subFinset H := by
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, zero_mem_subFinset H, add_zero x⟩

lemma add_subFinset_mono_right (S : Finset G) {H₁ H₂ : AddSubgroup G} (h : H₁ ≤ H₂) :
    S + subFinset H₁ ⊆ S + subFinset H₂ :=
  Finset.add_subset_add_left (subFinset_mono h)

lemma vadd_subFinset_card (x : G) (H : AddSubgroup G) :
    (x +ᵥ subFinset H).card = (subFinset H).card :=
  card_vadd_finset' x (subFinset H)

lemma mem_vadd_subFinset {x y : G} {H : AddSubgroup G} :
    y ∈ x +ᵥ subFinset H ↔ y - x ∈ H := by
  simp only [Finset.mem_vadd_finset, mem_subFinset, vadd_eq_add]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa using hh
  · intro hy
    exact ⟨y - x, hy, add_sub_cancel x y⟩

lemma vadd_subFinset_eq_of_mem {x y : G} {H : AddSubgroup G}
    (h : y ∈ x +ᵥ subFinset H) : y +ᵥ subFinset H = x +ᵥ subFinset H := by
  rw [mem_vadd_subFinset] at h
  ext z
  simp only [mem_vadd_subFinset]
  constructor
  · intro hz
    have : z - x = (z - y) + (y - x) := by abel
    rw [this]; exact H.add_mem hz h
  · intro hz
    have : z - y = (z - x) - (y - x) := by abel
    rw [this]; exact H.sub_mem hz h

lemma vadd_subFinset_disjoint_of_ne {x y : G} {H : AddSubgroup G}
    (h : x +ᵥ subFinset H ≠ y +ᵥ subFinset H) :
    Disjoint (x +ᵥ subFinset H) (y +ᵥ subFinset H) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact h ((vadd_subFinset_eq_of_mem hzx).symm.trans (vadd_subFinset_eq_of_mem hzy))

lemma vadd_subFinset_add_vadd_subFinset (x y : G) (H : AddSubgroup G) :
    (x +ᵥ subFinset H) + (y +ᵥ subFinset H) = (x + y) +ᵥ subFinset H := by
  ext z
  simp only [Finset.mem_add, mem_vadd_subFinset]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    have : u + v - (x + y) = (u - x) + (v - y) := by abel
    rw [this]; exact H.add_mem hu hv
  · intro hz
    refine ⟨x, by simp [H.zero_mem], z - x, ?_, by abel⟩
    have : z - x - y = z - (x + y) := by abel
    rw [this]; exact hz

omit [Fintype G] in
lemma finsetStab_vadd (g : G) (S : Finset G) :
    finsetStab (g +ᵥ S) = finsetStab S := by
  ext x
  simp only [mem_finsetStab]
  constructor
  · intro hx
    have h1 : (-g) +ᵥ (x +ᵥ (g +ᵥ S)) = (-g) +ᵥ (g +ᵥ S) := congrArg ((-g) +ᵥ ·) hx
    rw [← add_vadd_finset', ← add_vadd_finset', ← add_vadd_finset'] at h1
    have hl : -g + x + g = x := by abel
    have hr : -g + g = 0 := by abel
    rw [hl, hr, zero_vadd_finset'] at h1
    exact h1
  · intro hx
    rw [← add_vadd_finset', add_comm x g, add_vadd_finset', hx]

omit [Fintype G] in
lemma vadd_finset_add_left (g : G) (A B : Finset G) :
    g +ᵥ (A + B) = (g +ᵥ A) + B := by
  ext x
  simp only [Finset.mem_vadd_finset, Finset.mem_add, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨g + a, ⟨a, ha, rfl⟩, b, hb, add_assoc g a b⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, (add_assoc g a b).symm⟩

omit [Fintype G] in
lemma vadd_finset_add_right (g : G) (A B : Finset G) :
    g +ᵥ (A + B) = A + (g +ᵥ B) := by
  rw [add_comm A B, vadd_finset_add_left, add_comm]

omit [Fintype G] in
lemma finsetStab_le_of_add_right (A B : Finset G) :
    finsetStab B ≤ finsetStab (A + B) := by
  intro g hg
  rw [mem_finsetStab] at hg ⊢
  rw [vadd_finset_add_right, hg]

lemma finsetStab_subset_of_subset_coset {S : Finset G} (hS : S.Nonempty)
    {z : G} {H : AddSubgroup G} (hsub : S ⊆ z +ᵥ subFinset H) :
    finsetStab S ≤ H := by
  intro g hg
  obtain ⟨s, hs⟩ := hS
  have hgs : g + s ∈ S := by
    have : g + s ∈ g +ᵥ S := Finset.vadd_mem_vadd_finset hs
    rwa [mem_finsetStab.mp hg] at this
  have hsH : s - z ∈ H := mem_vadd_subFinset.mp (hsub hs)
  have hgsH : g + s - z ∈ H := mem_vadd_subFinset.mp (hsub hgs)
  have : g = (g + s - z) - (s - z) := by abel
  rw [this]; exact H.sub_mem hgsH hsH

lemma finsetStab_lt_of_ssubset_coset {S : Finset G} (hS : S.Nonempty)
    {z : G} {H : AddSubgroup G} (hsub : S ⊆ z +ᵥ subFinset H)
    (hne : S ≠ z +ᵥ subFinset H) :
    finsetStab S < H := by
  refine lt_of_le_of_ne (finsetStab_subset_of_subset_coset hS hsub) ?_
  intro heq
  apply hne
  apply Finset.Subset.antisymm hsub
  obtain ⟨s, hs⟩ := hS
  have hsz : s +ᵥ subFinset H = z +ᵥ subFinset H := vadd_subFinset_eq_of_mem (hsub hs)
  rw [← hsz]
  intro y hy
  rw [mem_vadd_subFinset] at hy
  have hmem : y - s ∈ finsetStab S := heq ▸ hy
  have : (y - s) + s ∈ (y - s) +ᵥ S := Finset.vadd_mem_vadd_finset hs
  rw [mem_finsetStab.mp hmem, sub_add_cancel] at this
  exact this

/-! ### Quotient bridge -/

lemma card_add_subFinset_eq_mul_image (S : Finset G) (H : AddSubgroup G)
    [DecidableEq (G ⧸ H)] :
    (S + subFinset H).card =
      (S.image (QuotientAddGroup.mk' H)).card * (subFinset H).card := by
  let π := QuotientAddGroup.mk' H
  have hpart : S + subFinset H =
      (S.image π).biUnion (fun q => Finset.univ.filter (fun x : G => π x = q)) := by
    ext x
    simp only [Finset.mem_add, mem_subFinset, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, h, hh, rfl⟩
      refine ⟨π s, ⟨s, hs, rfl⟩, ?_⟩
      change (QuotientAddGroup.mk (s + h) : G ⧸ H) = QuotientAddGroup.mk s
      rw [QuotientAddGroup.eq]
      have : -(s + h) + s = -h := by abel
      rw [this]; exact H.neg_mem hh
    · rintro ⟨_, ⟨s, hs, rfl⟩, hEq⟩
      have hdiff : -s + x ∈ H := QuotientAddGroup.eq.mp hEq.symm
      exact ⟨s, hs, -s + x, hdiff, by abel⟩
  rw [hpart, Finset.card_biUnion]
  · have hfib : ∀ q ∈ S.image π,
        (Finset.univ.filter (fun x : G => π x = q)).card = (subFinset H).card := by
      intro q hq
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hq
      have hset : Finset.univ.filter (fun x : G => π x = π s) = s +ᵥ subFinset H := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_vadd_subFinset]
        change (QuotientAddGroup.mk x : G ⧸ H) = QuotientAddGroup.mk s ↔ x - s ∈ H
        rw [QuotientAddGroup.eq]
        constructor
        · intro hx
          have : x - s = -(-x + s) := by abel
          rw [this]; exact H.neg_mem hx
        · intro hx
          have : -x + s = -(x - s) := by abel
          rw [this]; exact H.neg_mem hx
      rw [hset, vadd_subFinset_card]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  · intro q₁ _ q₂ _ hne
    show Disjoint (Finset.univ.filter (fun x : G => π x = q₁))
      (Finset.univ.filter (fun x : G => π x = q₂))
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)

lemma finsetStab_image_quotient_eq_bot (S : Finset G)
    [DecidableEq (G ⧸ finsetStab S)] :
    finsetStab (S.image (QuotientAddGroup.mk' (finsetStab S))) = ⊥ := by
  let K := finsetStab S
  let π := QuotientAddGroup.mk' K
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K q
  rw [AddSubgroup.mem_bot]
  change (QuotientAddGroup.mk g : G ⧸ K) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  show g +ᵥ S = S
  have hq' : π g +ᵥ S.image π = S.image π := hq
  have hS_eq : S + subFinset K = S := add_subFinset_eq_self le_rfl
  ext x
  constructor
  · intro hx
    rw [Finset.mem_vadd_finset] at hx
    rcases hx with ⟨s, hs, rfl⟩
    have hmem : π (g + s) ∈ π g +ᵥ S.image π := by
      rw [map_add]
      exact Finset.vadd_mem_vadd_finset (Finset.mem_image_of_mem π hs)
    rw [hq', Finset.mem_image] at hmem
    rcases hmem with ⟨t, ht, hEq⟩
    have hdiff : -t + (g + s) ∈ K := QuotientAddGroup.eq.mp hEq
    rw [← hS_eq]
    exact Finset.mem_add.mpr ⟨t, ht, -t + (g + s), mem_subFinset.mpr hdiff, by show t + (-t + (g + s)) = g + s; abel⟩
  · intro hx
    rw [Finset.mem_vadd_finset]
    refine ⟨-g + x, ?_, by show g + (-g + x) = x; abel⟩
    have hmem : π (-g + x) ∈ -(π g) +ᵥ S.image π := by
      rw [map_add, map_neg]
      exact Finset.vadd_mem_vadd_finset (Finset.mem_image_of_mem π hx)
    have hneg : -(π g) +ᵥ S.image π = S.image π :=
      (finsetStab (S.image π)).neg_mem hq
    rw [hneg, Finset.mem_image] at hmem
    rcases hmem with ⟨t, ht, hEq⟩
    have hdiff : -t + (-g + x) ∈ K := QuotientAddGroup.eq.mp hEq
    rw [← hS_eq]
    exact Finset.mem_add.mpr ⟨t, ht, -t + (-g + x), mem_subFinset.mpr hdiff, by abel⟩

/-! ### Helper for DeVos's two-coset step -/

lemma card_sub_coset_drop {X : Finset G} {H H' : AddSubgroup G} (hH' : H' ≤ H)
    {a : G} (ha : a ∈ X) :
    (X + subFinset H').card + (subFinset H).card ≤
      (X + subFinset H).card + ((X + subFinset H') ∩ (a +ᵥ subFinset H)).card := by
  have hsub : X + subFinset H' ⊆ X + subFinset H := add_subFinset_mono_right X hH'
  have hcos : a +ᵥ subFinset H ⊆ X + subFinset H := by
    intro y hy
    rw [mem_vadd_subFinset] at hy
    exact Finset.mem_add.mpr ⟨a, ha, y - a, mem_subFinset.mpr hy, by abel⟩
  have hU : (X + subFinset H') ∪ (a +ᵥ subFinset H) ⊆ X + subFinset H :=
    Finset.union_subset hsub hcos
  have hcard := Finset.card_le_card hU
  have hadd := Finset.card_union_add_card_inter (X + subFinset H') (a +ᵥ subFinset H)
  rw [vadd_subFinset_card] at hadd
  omega

lemma card_sub_two_cosets_drop {X : Finset G} {H H' : AddSubgroup G} (hH' : H' ≤ H)
    {a b : G} (ha : a ∈ X) (hb : b ∈ X)
    (hne : a +ᵥ subFinset H ≠ b +ᵥ subFinset H) :
    (X + subFinset H').card + 2 * (subFinset H).card ≤
      (X + subFinset H).card +
        ((X + subFinset H') ∩ (a +ᵥ subFinset H)).card +
        ((X + subFinset H') ∩ (b +ᵥ subFinset H)).card := by
  have hsub : X + subFinset H' ⊆ X + subFinset H := add_subFinset_mono_right X hH'
  have hcosA : a +ᵥ subFinset H ⊆ X + subFinset H := by
    intro y hy
    rw [mem_vadd_subFinset] at hy
    exact Finset.mem_add.mpr ⟨a, ha, y - a, mem_subFinset.mpr hy, by abel⟩
  have hcosB : b +ᵥ subFinset H ⊆ X + subFinset H := by
    intro y hy
    rw [mem_vadd_subFinset] at hy
    exact Finset.mem_add.mpr ⟨b, hb, y - b, mem_subFinset.mpr hy, by abel⟩
  have hdisj : Disjoint (a +ᵥ subFinset H) (b +ᵥ subFinset H) :=
    vadd_subFinset_disjoint_of_ne hne
  have hU : (X + subFinset H') ∪ ((a +ᵥ subFinset H) ∪ (b +ᵥ subFinset H)) ⊆
      X + subFinset H :=
    Finset.union_subset hsub (Finset.union_subset hcosA hcosB)
  have h1 := Finset.card_le_card hU
  have h2 := Finset.card_union_add_card_inter (X + subFinset H')
    ((a +ᵥ subFinset H) ∪ (b +ᵥ subFinset H))
  have h3 : ((a +ᵥ subFinset H) ∪ (b +ᵥ subFinset H)).card = 2 * (subFinset H).card := by
    rw [Finset.card_union_of_disjoint hdisj, vadd_subFinset_card, vadd_subFinset_card]; omega
  have h4 : ((X + subFinset H') ∩ ((a +ᵥ subFinset H) ∪ (b +ᵥ subFinset H))).card =
      ((X + subFinset H') ∩ (a +ᵥ subFinset H)).card +
      ((X + subFinset H') ∩ (b +ᵥ subFinset H)).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  omega

lemma inter_coset_add_subFinset {X : Finset G} {H H' : AddSubgroup G} (hH' : H' ≤ H) (a : G) :
    (X + subFinset H') ∩ (a +ᵥ subFinset H) = (X ∩ (a +ᵥ subFinset H)) + subFinset H' := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_add, mem_vadd_subFinset, mem_subFinset]
  constructor
  · rintro ⟨⟨x, hx, h, hh, rfl⟩, hya⟩
    refine ⟨x, ⟨hx, ?_⟩, h, hh, rfl⟩
    have : x - a = (x + h - a) - h := by abel
    rw [this]; exact H.sub_mem hya (hH' hh)
  · rintro ⟨x, ⟨hx, hxa⟩, h, hh, rfl⟩
    refine ⟨⟨x, hx, h, hh, rfl⟩, ?_⟩
    have : x + h - a = (x - a) + h := by abel
    rw [this]; exact H.add_mem hxa (hH' hh)

lemma card_inter_add_stabs_le_coset {X₁ X₂ : Finset G} {H H₁ H₂ : AddSubgroup G}
    {z c : G}
    (hH₁ : H₁ ≤ H) (hH₂ : H₂ ≤ H)
    (hS₁ : H₁ ≤ finsetStab X₁) (hS₂ : H₂ ≤ finsetStab X₂)
    (hX₁ : X₁ ⊆ c +ᵥ subFinset H) (_hX₂ : X₂ ⊆ c +ᵥ subFinset H)
    (hz : z ∈ c +ᵥ subFinset H) (hz₁ : z ∉ X₁) (hz₂ : z ∉ X₂) :
    (X₁ ∩ X₂).card + (subFinset H₁).card + (subFinset H₂).card ≤
      (subFinset H).card + (subFinset (H₁ ⊓ H₂)).card := by
  have h1_sub : z +ᵥ subFinset H₁ ⊆ c +ᵥ subFinset H := by
    intro y hy
    rw [mem_vadd_subFinset] at hy hz ⊢
    have : y - c = (y - z) + (z - c) := by abel
    rw [this]; exact H.add_mem (hH₁ hy) hz
  have h2_sub : z +ᵥ subFinset H₂ ⊆ c +ᵥ subFinset H := by
    intro y hy
    rw [mem_vadd_subFinset] at hy hz ⊢
    have : y - c = (y - z) + (z - c) := by abel
    rw [this]; exact H.add_mem (hH₂ hy) hz
  have h1_disj : Disjoint (X₁ ∩ X₂) (z +ᵥ subFinset H₁) := by
    rw [Finset.disjoint_left]
    intro y hy hzy
    rw [mem_vadd_subFinset] at hzy
    have hyX₁ : y ∈ X₁ := (Finset.mem_inter.mp hy).1
    have hneg : -(y - z) ∈ finsetStab X₁ := hS₁ (H₁.neg_mem hzy)
    have : -(y - z) + y ∈ -(y - z) +ᵥ X₁ := Finset.vadd_mem_vadd_finset hyX₁
    rw [mem_finsetStab.mp hneg] at this
    have heq : -(y - z) + y = z := by abel
    rw [heq] at this
    exact hz₁ this
  have h2_disj : Disjoint (X₁ ∩ X₂) (z +ᵥ subFinset H₂) := by
    rw [Finset.disjoint_left]
    intro y hy hzy
    rw [mem_vadd_subFinset] at hzy
    have hyX₂ : y ∈ X₂ := (Finset.mem_inter.mp hy).2
    have hneg : -(y - z) ∈ finsetStab X₂ := hS₂ (H₂.neg_mem hzy)
    have : -(y - z) + y ∈ -(y - z) +ᵥ X₂ := Finset.vadd_mem_vadd_finset hyX₂
    rw [mem_finsetStab.mp hneg] at this
    have heq : -(y - z) + y = z := by abel
    rw [heq] at this
    exact hz₂ this
  have hdisj : Disjoint (X₁ ∩ X₂) ((z +ᵥ subFinset H₁) ∪ (z +ᵥ subFinset H₂)) :=
    Finset.disjoint_union_right.mpr ⟨h1_disj, h2_disj⟩
  have hU_sub : (X₁ ∩ X₂) ∪ ((z +ᵥ subFinset H₁) ∪ (z +ᵥ subFinset H₂)) ⊆
      c +ᵥ subFinset H :=
    Finset.union_subset (Finset.inter_subset_left.trans hX₁) (Finset.union_subset h1_sub h2_sub)
  have hle := Finset.card_le_card hU_sub
  rw [Finset.card_union_of_disjoint hdisj, vadd_subFinset_card] at hle
  have hinter : (z +ᵥ subFinset H₁) ∩ (z +ᵥ subFinset H₂) = z +ᵥ subFinset (H₁ ⊓ H₂) := by
    ext y
    simp only [Finset.mem_inter, mem_vadd_subFinset, AddSubgroup.mem_inf]
  have hunion := Finset.card_union_add_card_inter (z +ᵥ subFinset H₁) (z +ᵥ subFinset H₂)
  rw [hinter, vadd_subFinset_card, vadd_subFinset_card, vadd_subFinset_card] at hunion
  omega

end Stabilizer

/-! ### Kneser's Addition Theorem -/

/-- Strong-induction form of Kneser's addition theorem over all finite additive abelian groups. -/
private theorem kneser_aux :
    ∀ n : ℕ, ∀ (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (A B : Finset G), A.Nonempty → B.Nonempty → (A + B).card + A.card ≤ n →
      (A + subFinset (finsetStab (A + B))).card +
        (B + subFinset (finsetStab (A + B))).card ≤
        (A + B).card + (subFinset (finsetStab (A + B))).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ A B hA hB hle
    classical
    let K := finsetStab (A + B)
    -- Base case: |A| = 1
    by_cases hA1 : A.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
      have hAB : ({a} : Finset G) + B = a +ᵥ B := by
        ext x; simp [Finset.mem_add, Finset.mem_vadd_finset]
      have hK_eq : K = finsetStab B := by
        show finsetStab ({a} + B) = finsetStab B
        rw [hAB, finsetStab_vadd]
      have hAK : ({a} : Finset G) + subFinset K = a +ᵥ subFinset K := by
        ext x; simp [Finset.mem_add, Finset.mem_vadd_finset]
      have hBK : B + subFinset K = B := by
        rw [hK_eq]; exact add_subFinset_eq_self le_rfl
      change ({a} + subFinset K).card + (B + subFinset K).card ≤
        ({a} + B).card + (subFinset K).card
      rw [hAK, hBK, hAB, vadd_subFinset_card, card_vadd_finset']
      omega
    -- Now |A| ≥ 2
    have hA2 : 2 ≤ A.card := by
      have := Finset.card_pos.mpr hA
      omega
    -- Case 1: K ≠ ⊥ (quotient by K)
    by_cases hKbot : K = ⊥
    · -- Case 2: K = ⊥. We want |A| + |B| ≤ |A + B| + 1.
      have hK_card : (subFinset K).card = 1 := by
        have hsub : subFinset K = {0} := by
          ext x
          rw [mem_subFinset, hKbot, AddSubgroup.mem_bot, Finset.mem_singleton]
        rw [hsub, Finset.card_singleton]
      have hAK : A + subFinset K = A := by
        have hsub : subFinset K = {0} := by
          ext x; rw [mem_subFinset, hKbot, AddSubgroup.mem_bot, Finset.mem_singleton]
        rw [hsub]; ext x; simp [Finset.mem_add]
      have hBK : B + subFinset K = B := by
        have hsub : subFinset K = {0} := by
          ext x; rw [mem_subFinset, hKbot, AddSubgroup.mem_bot, Finset.mem_singleton]
        rw [hsub]; ext x; simp [Finset.mem_add]
      rw [hAK, hBK, hK_card]
      -- Step 2a: Find e ∈ G such that 0 < |(A ∩ (-e +ᵥ B))| < |A|
      have hex_e : ∃ e : G, (A ∩ ((-e) +ᵥ B)).Nonempty ∧ (A ∩ ((-e) +ᵥ B)).card < A.card := by
        by_contra hno
        push Not at hno
        obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        obtain ⟨b₀, hb₀⟩ := hB
        have hstabB : a₁ - a₂ ∈ finsetStab B := by
          have hsubB : (a₁ - a₂) +ᵥ B ⊆ B := by
            intro y hy
            rw [Finset.mem_vadd_finset] at hy
            rcases hy with ⟨b, hb, rfl⟩
            let e := b - a₂
            have hne_inter : (A ∩ ((-e) +ᵥ B)).Nonempty := by
              refine ⟨a₂, Finset.mem_inter.mpr ⟨ha₂, ?_⟩⟩
              rw [Finset.mem_vadd_finset]
              exact ⟨b, hb, by simp [e]⟩
            have hcard_ge := hno e hne_inter
            have hEq : A ∩ ((-e) +ᵥ B) = A :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_ge
            have ha₁_mem : a₁ ∈ (-e) +ᵥ B := (Finset.mem_inter.mp (hEq.symm ▸ ha₁)).2
            rw [Finset.mem_vadd_finset] at ha₁_mem
            rcases ha₁_mem with ⟨b', hb', hEq'⟩
            have heq2 : b' = (a₁ - a₂) + b := by
              have h1 : -(b - a₂) + b' = a₁ := hEq'
              calc b' = (b - a₂) + (-(b - a₂) + b') := by abel
                _ = (b - a₂) + a₁ := by rw [h1]
                _ = (a₁ - a₂) + b := by abel
            change (a₁ - a₂) + b ∈ B
            rwa [← heq2]
          exact Finset.eq_of_subset_of_card_le hsubB (by rw [card_vadd_finset'])
        have hmemK : a₁ - a₂ ∈ K := finsetStab_le_of_add_right A B hstabB
        rw [hKbot, AddSubgroup.mem_bot] at hmemK
        exact hne (sub_eq_zero.mp hmemK)
      obtain ⟨e, hAe_ne, hAe_lt⟩ := hex_e
      -- Work with B' = (-e) +ᵥ B (same card, translated sumset with same card and stabilizer)
      let B' := (-e) +ᵥ B
      have hB'_ne : B'.Nonempty := hB.vadd_finset
      have hB'_card : B'.card = B.card := card_vadd_finset' (-e) B
      have hAB'_eq : A + B' = (-e) +ᵥ (A + B) := by
        rw [vadd_finset_add_right]
      have hAB'_card : (A + B').card = (A + B).card := by
        rw [hAB'_eq, card_vadd_finset']
      have hAB'_stab : finsetStab (A + B') = ⊥ := by
        rw [hAB'_eq, finsetStab_vadd]; exact hKbot
      -- Suffices to show A.card + B'.card ≤ (A + B').card + 1
      suffices hgoal : A.card + B'.card ≤ (A + B').card + 1 by
        omega
      -- Convergent predicate: P (C, H)
      let IsConv (C : Finset G) (H : AddSubgroup G) : Prop :=
        C.Nonempty ∧ C ⊆ A + B' ∧ H ≤ finsetStab C ∧
          (A ∩ B').card + ((A ∪ B') + subFinset H).card ≤ C.card + (subFinset H).card
      -- Existence of a convergent via (A ∩ B') + (A ∪ B')
      have hex_conv : ∃ H : AddSubgroup G, ∃ C : Finset G, IsConv C H := by
        let A₁ := A ∩ B'
        let B₁ := A ∪ B'
        have hA₁_ne : A₁.Nonempty := hAe_ne
        have hB₁_ne : B₁.Nonempty := hA.mono Finset.subset_union_left
        have hC₀_sub : A₁ + B₁ ⊆ A + B' := by
          intro x hx
          rcases Finset.mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
          have ⟨huA, huB⟩ := Finset.mem_inter.mp hu
          rcases Finset.mem_union.mp hv with hvA | hvB
          · exact Finset.mem_add.mpr ⟨v, hvA, u, huB, add_comm v u⟩
          · exact Finset.mem_add.mpr ⟨u, huA, v, hvB, rfl⟩
        have hlt_n : (A₁ + B₁).card + A₁.card < n := by
          have h1 := Finset.card_le_card hC₀_sub
          have h2 : A₁.card < A.card := hAe_lt
          omega
        have hIH := ih ((A₁ + B₁).card + A₁.card) hlt_n G A₁ B₁ hA₁_ne hB₁_ne le_rfl
        let H₀ := finsetStab (A₁ + B₁)
        refine ⟨H₀, A₁ + B₁, hA₁_ne.add hB₁_ne, hC₀_sub, le_rfl, ?_⟩
        have hA₁_le : A₁.card ≤ (A₁ + subFinset H₀).card :=
          Finset.card_le_card (subset_add_subFinset A₁ H₀)
        change (A₁ + subFinset H₀).card + (B₁ + subFinset H₀).card ≤
          (A₁ + B₁).card + (subFinset H₀).card at hIH
        change A₁.card + (B₁ + subFinset H₀).card ≤ (A₁ + B₁).card + (subFinset H₀).card
        omega
      -- Choose a convergent (C, H) minimizing (subFinset H).card
      let S_sizes : Set ℕ := {k | ∃ H : AddSubgroup G, ∃ C : Finset G,
        IsConv C H ∧ (subFinset H).card = k}
      have hS_ne : S_sizes.Nonempty := by
        rcases hex_conv with ⟨H, C, hCH⟩
        exact ⟨(subFinset H).card, H, C, hCH, rfl⟩
      let kmin := Nat.find hS_ne
      have hkmin_spec := Nat.find_spec hS_ne
      have hkmin_min : ∀ H' C', IsConv C' H' → kmin ≤ (subFinset H').card := fun H' C' h =>
        Nat.find_min' hS_ne ⟨H', C', h, rfl⟩
      rcases hkmin_spec with ⟨H, C, ⟨hC_ne, hC_sub, hH_stab, hC_ineq⟩, hH_card⟩
      -- If |H| = 1, we are done!
      by_cases hH1 : (subFinset H).card = 1
      · have hHbot : H = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have hsub : ({0} : Finset G) ⊆ subFinset H := by
            simp [zero_mem_subFinset]
          have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hH1])
          have : x ∈ ({0} : Finset G) := heq ▸ mem_subFinset.mpr hx
          simpa using this
        have hU_eq : (A ∪ B') + subFinset H = A ∪ B' := by
          have : subFinset H = {0} := by
            ext x; rw [mem_subFinset, hHbot, AddSubgroup.mem_bot, Finset.mem_singleton]
          rw [this]; ext x; simp [Finset.mem_add]
        rw [hU_eq, hH1] at hC_ineq
        have hAB_sum := Finset.card_union_add_card_inter A B'
        have hC_le := Finset.card_le_card hC_sub
        omega
      -- Otherwise |H| > 1, so H ≠ ⊥
      have hH_ne_bot : H ≠ ⊥ := by
        intro hbot
        apply hH1
        have : subFinset H = {0} := by
          ext x; rw [mem_subFinset, hbot, AddSubgroup.mem_bot, Finset.mem_singleton]
        rw [this, Finset.card_singleton]
      -- Since stab(A + B') = ⊥ and H ≠ ⊥, there exist a ∈ A, b ∈ B' with (a+b)+H ⊄ A + B'
      have hex_ab : ∃ a ∈ A, ∃ b ∈ B', ¬ ((a + b) +ᵥ subFinset H ⊆ A + B') := by
        by_contra hall
        push Not at hall
        have hH_le : H ≤ finsetStab (A + B') := by
          rw [le_finsetStab_iff]
          apply Finset.Subset.antisymm _ (subset_add_subFinset (A + B') H)
          intro x hx
          rcases Finset.mem_add.mp hx with ⟨s, hs, h, hh, rfl⟩
          rcases Finset.mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
          exact hall a ha b hb (mem_vadd_subFinset.mpr (by simpa using mem_subFinset.mp hh))
        rw [hAB'_stab] at hH_le
        exact hH_ne_bot (le_bot_iff.mp hH_le)
      obtain ⟨a, haA, b, hbB', hcos_not_sub⟩ := hex_ab
      -- The coset (a + b) + H is disjoint from C
      have hcos_disj_C : Disjoint C ((a + b) +ᵥ subFinset H) := by
        rw [Finset.disjoint_left]
        intro x hxC hxcos
        apply hcos_not_sub
        intro y hy
        have hEq : x +ᵥ subFinset H = (a + b) +ᵥ subFinset H := vadd_subFinset_eq_of_mem hxcos
        rw [← hEq, mem_vadd_subFinset] at hy
        have hyC : y ∈ C + subFinset H :=
          Finset.mem_add.mpr ⟨x, hxC, y - x, mem_subFinset.mpr hy, by abel⟩
        rw [add_subFinset_eq_self hH_stab] at hyC
        exact hC_sub hyC
      -- Define single-coset pieces
      let A₁ := A ∩ (a +ᵥ subFinset H)
      let B₁ := B' ∩ (b +ᵥ subFinset H)
      let A₂ := A ∩ (b +ᵥ subFinset H)
      let B₂ := B' ∩ (a +ᵥ subFinset H)
      have hA₁_ne : A₁.Nonempty := ⟨a, Finset.mem_inter.mpr ⟨haA, mem_vadd_subFinset.mpr (by simp [H.zero_mem])⟩⟩
      have hB₁_ne : B₁.Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hbB', mem_vadd_subFinset.mpr (by simp [H.zero_mem])⟩⟩
      have hX₁_cos : A₁ + B₁ ⊆ (a + b) +ᵥ subFinset H := by
        rw [← vadd_subFinset_add_vadd_subFinset]
        exact Finset.add_subset_add Finset.inter_subset_right Finset.inter_subset_right
      have hX₁_sub : A₁ + B₁ ⊆ A + B' :=
        Finset.add_subset_add Finset.inter_subset_left Finset.inter_subset_left
      have hX₁_ne_cos : A₁ + B₁ ≠ (a + b) +ᵥ subFinset H := fun h => hcos_not_sub (h ▸ hX₁_sub)
      have hX₁_disj_C : Disjoint C (A₁ + B₁) := hcos_disj_C.mono_right hX₁_cos
      have hX₁_lt_n : (A₁ + B₁).card + A₁.card < n := by
        have h1 : (C ∪ (A₁ + B₁)).card ≤ (A + B').card :=
          Finset.card_le_card (Finset.union_subset hC_sub hX₁_sub)
        rw [Finset.card_union_of_disjoint hX₁_disj_C] at h1
        have hC_pos := Finset.card_pos.mpr hC_ne
        have hA₁_le : A₁.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        omega
      let H₁ := finsetStab (A₁ + B₁)
      have hH₁_lt : H₁ < H := finsetStab_lt_of_ssubset_coset (hA₁_ne.add hB₁_ne) hX₁_cos hX₁_ne_cos
      have hH₁_card_lt : (subFinset H₁).card < (subFinset H).card := card_subFinset_lt_of_lt hH₁_lt
      have hIH₁ : (A₁ + subFinset H₁).card + (B₁ + subFinset H₁).card ≤
          (A₁ + B₁).card + (subFinset H₁).card :=
        ih ((A₁ + B₁).card + A₁.card) hX₁_lt_n G A₁ B₁ hA₁_ne hB₁_ne le_rfl
      -- Subcase 5a: a + H = b + H
      by_cases hcos_eq : a +ᵥ subFinset H = b +ᵥ subFinset H
      · -- C' = C ∪ (A₁ + B₁) with H₁ is a convergent with |H₁| < |H|
        have hconv1 : IsConv (C ∪ (A₁ + B₁)) H₁ := by
          refine ⟨hC_ne.mono Finset.subset_union_left, Finset.union_subset hC_sub hX₁_sub, ?_, ?_⟩
          · intro g hg
            rw [mem_finsetStab, Finset.vadd_finset_union, mem_finsetStab.mp (hH_stab (hH₁_lt.le hg)),
                mem_finsetStab.mp hg]
          · have hdrop := card_sub_coset_drop hH₁_lt.le (Finset.mem_union_left B' haA : a ∈ A ∪ B')
            have hinter : ((A ∪ B') + subFinset H₁) ∩ (a +ᵥ subFinset H) =
                (A₁ + subFinset H₁) ∪ (B₁ + subFinset H₁) := by
              rw [inter_coset_add_subFinset hH₁_lt.le, Finset.union_inter_distrib_right,
                  Finset.union_add]
              simp only [A₁, B₁, hcos_eq]
            have hle_u : (((A ∪ B') + subFinset H₁) ∩ (a +ᵥ subFinset H)).card ≤
                (A₁ + subFinset H₁).card + (B₁ + subFinset H₁).card := by
              rw [hinter]; exact Finset.card_union_le _ _
            rw [Finset.card_union_of_disjoint hX₁_disj_C]
            omega
        have := hkmin_min H₁ (C ∪ (A₁ + B₁)) hconv1
        omega
      -- Subcase 5b: a + H ≠ b + H
      · -- First check if B₂ = ∅ or A₂ = ∅
        by_cases hB₂_empty : B₂ = ∅
        · have hconv1 : IsConv (C ∪ (A₁ + B₁)) H₁ := by
            refine ⟨hC_ne.mono Finset.subset_union_left, Finset.union_subset hC_sub hX₁_sub, ?_, ?_⟩
            · intro g hg
              rw [mem_finsetStab, Finset.vadd_finset_union, mem_finsetStab.mp (hH_stab (hH₁_lt.le hg)),
                  mem_finsetStab.mp hg]
            · have hdrop := card_sub_coset_drop hH₁_lt.le (Finset.mem_union_left B' haA : a ∈ A ∪ B')
              have hinter : ((A ∪ B') + subFinset H₁) ∩ (a +ᵥ subFinset H) = A₁ + subFinset H₁ := by
                rw [inter_coset_add_subFinset hH₁_lt.le, Finset.union_inter_distrib_right]
                change (A₁ ∪ B₂) + subFinset H₁ = A₁ + subFinset H₁
                rw [hB₂_empty, Finset.union_empty]
              rw [hinter] at hdrop
              rw [Finset.card_union_of_disjoint hX₁_disj_C]
              omega
          have := hkmin_min H₁ (C ∪ (A₁ + B₁)) hconv1
          omega
        by_cases hA₂_empty : A₂ = ∅
        · have hconv1 : IsConv (C ∪ (A₁ + B₁)) H₁ := by
            refine ⟨hC_ne.mono Finset.subset_union_left, Finset.union_subset hC_sub hX₁_sub, ?_, ?_⟩
            · intro g hg
              rw [mem_finsetStab, Finset.vadd_finset_union, mem_finsetStab.mp (hH_stab (hH₁_lt.le hg)),
                  mem_finsetStab.mp hg]
            · have hdrop := card_sub_coset_drop hH₁_lt.le (Finset.mem_union_right A hbB' : b ∈ A ∪ B')
              have hinter : ((A ∪ B') + subFinset H₁) ∩ (b +ᵥ subFinset H) = B₁ + subFinset H₁ := by
                rw [inter_coset_add_subFinset hH₁_lt.le, Finset.union_inter_distrib_right]
                change (A₂ ∪ B₁) + subFinset H₁ = B₁ + subFinset H₁
                rw [hA₂_empty, Finset.empty_union]
              rw [hinter] at hdrop
              rw [Finset.card_union_of_disjoint hX₁_disj_C]
              omega
          have := hkmin_min H₁ (C ∪ (A₁ + B₁)) hconv1
          omega
        -- Both A₂ and B₂ are nonempty!
        have hA₂_ne : A₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA₂_empty
        have hB₂_ne : B₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB₂_empty
        have hX₂_cos : A₂ + B₂ ⊆ (a + b) +ᵥ subFinset H := by
          rw [add_comm a b, ← vadd_subFinset_add_vadd_subFinset]
          exact Finset.add_subset_add Finset.inter_subset_right Finset.inter_subset_right
        have hX₂_sub : A₂ + B₂ ⊆ A + B' :=
          Finset.add_subset_add Finset.inter_subset_left Finset.inter_subset_left
        have hX₂_ne_cos : A₂ + B₂ ≠ (a + b) +ᵥ subFinset H := fun h => hcos_not_sub (h ▸ hX₂_sub)
        have hX₂_disj_C : Disjoint C (A₂ + B₂) := hcos_disj_C.mono_right hX₂_cos
        have hX₂_lt_n : (A₂ + B₂).card + A₂.card < n := by
          have h1 : (C ∪ (A₂ + B₂)).card ≤ (A + B').card :=
            Finset.card_le_card (Finset.union_subset hC_sub hX₂_sub)
          rw [Finset.card_union_of_disjoint hX₂_disj_C] at h1
          have hC_pos := Finset.card_pos.mpr hC_ne
          have hA₂_le : A₂.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
          omega
        let H₂ := finsetStab (A₂ + B₂)
        have hH₂_lt : H₂ < H := finsetStab_lt_of_ssubset_coset (hA₂_ne.add hB₂_ne) hX₂_cos hX₂_ne_cos
        have hIH₂ : (A₂ + subFinset H₂).card + (B₂ + subFinset H₂).card ≤
            (A₂ + B₂).card + (subFinset H₂).card :=
          ih ((A₂ + B₂).card + A₂.card) hX₂_lt_n G A₂ B₂ hA₂_ne hB₂_ne le_rfl
        -- Form C' = C ∪ (A₁ + B₁) ∪ (A₂ + B₂) and H' = H₁ ⊓ H₂
        let H' := H₁ ⊓ H₂
        have hH'_le_H₁ : H' ≤ H₁ := inf_le_left
        have hH'_le_H₂ : H' ≤ H₂ := inf_le_right
        have hH'_lt_H : H' < H := lt_of_le_of_lt hH'_le_H₁ hH₁_lt
        have hH'_card_lt : (subFinset H').card < (subFinset H).card := card_subFinset_lt_of_lt hH'_lt_H
        -- Pick z ∈ ((a + b) + H) \ ((A₁ + B₁) ∪ (A₂ + B₂))
        have hex_z : ∃ z ∈ (a + b) +ᵥ subFinset H, z ∉ (A₁ + B₁) ∧ z ∉ (A₂ + B₂) := by
          by_contra hall
          push Not at hall
          apply hcos_not_sub
          intro z hz
          by_cases h1 : z ∈ A₁ + B₁
          · exact hX₁_sub h1
          · exact hX₂_sub (hall z hz h1)
        obtain ⟨z, hz_cos, hz₁, hz₂⟩ := hex_z
        have hkey : ((A₁ + B₁) ∩ (A₂ + B₂)).card + (subFinset H₁).card + (subFinset H₂).card ≤
            (subFinset H).card + (subFinset H').card :=
          card_inter_add_stabs_le_coset hH₁_lt.le hH₂_lt.le le_rfl le_rfl
            hX₁_cos hX₂_cos hz_cos hz₁ hz₂
        have hX₁₂_disj_C : Disjoint C ((A₁ + B₁) ∪ (A₂ + B₂)) :=
          Finset.disjoint_union_right.mpr ⟨hX₁_disj_C, hX₂_disj_C⟩
        have hconv' : IsConv (C ∪ ((A₁ + B₁) ∪ (A₂ + B₂))) H' := by
          refine ⟨hC_ne.mono Finset.subset_union_left,
            Finset.union_subset hC_sub (Finset.union_subset hX₁_sub hX₂_sub), ?_, ?_⟩
          · intro g hg
            rw [mem_finsetStab, Finset.vadd_finset_union, Finset.vadd_finset_union,
                mem_finsetStab.mp (hH_stab (hH'_lt_H.le hg)),
                mem_finsetStab.mp (hH'_le_H₁ hg),
                mem_finsetStab.mp (hH'_le_H₂ hg)]
          · have hdrop := card_sub_two_cosets_drop hH'_lt_H.le
              (Finset.mem_union_left B' haA : a ∈ A ∪ B')
              (Finset.mem_union_right A hbB' : b ∈ A ∪ B') hcos_eq
            have hinterA : ((A ∪ B') + subFinset H') ∩ (a +ᵥ subFinset H) =
                (A₁ + subFinset H') ∪ (B₂ + subFinset H') := by
              rw [inter_coset_add_subFinset hH'_lt_H.le, Finset.union_inter_distrib_right,
                  Finset.union_add]
            have hinterB : ((A ∪ B') + subFinset H') ∩ (b +ᵥ subFinset H) =
                (A₂ + subFinset H') ∪ (B₁ + subFinset H') := by
              rw [inter_coset_add_subFinset hH'_lt_H.le, Finset.union_inter_distrib_right,
                  Finset.union_add]
            have hleA : (((A ∪ B') + subFinset H') ∩ (a +ᵥ subFinset H)).card ≤
                (A₁ + subFinset H').card + (B₂ + subFinset H').card := by
              rw [hinterA]; exact Finset.card_union_le _ _
            have hleB : (((A ∪ B') + subFinset H') ∩ (b +ᵥ subFinset H)).card ≤
                (A₂ + subFinset H').card + (B₁ + subFinset H').card := by
              rw [hinterB]; exact Finset.card_union_le _ _
            have hA₁_m : (A₁ + subFinset H').card ≤ (A₁ + subFinset H₁).card :=
              Finset.card_le_card (add_subFinset_mono_right A₁ hH'_le_H₁)
            have hB₁_m : (B₁ + subFinset H').card ≤ (B₁ + subFinset H₁).card :=
              Finset.card_le_card (add_subFinset_mono_right B₁ hH'_le_H₁)
            have hA₂_m : (A₂ + subFinset H').card ≤ (A₂ + subFinset H₂).card :=
              Finset.card_le_card (add_subFinset_mono_right A₂ hH'_le_H₂)
            have hB₂_m : (B₂ + subFinset H').card ≤ (B₂ + subFinset H₂).card :=
              Finset.card_le_card (add_subFinset_mono_right B₂ hH'_le_H₂)
            have hX_union := Finset.card_union_add_card_inter (A₁ + B₁) (A₂ + B₂)
            rw [Finset.card_union_of_disjoint hX₁₂_disj_C]
            omega
        have := hkmin_min H' (C ∪ ((A₁ + B₁) ∪ (A₂ + B₂))) hconv'
        omega
    · -- Case 1: K ≠ ⊥. Pass to G ⧸ K!
      let π := QuotientAddGroup.mk' K
      let Aq := A.image π
      let Bq := B.image π
      have hAq_ne : Aq.Nonempty := hA.image π
      have hBq_ne : Bq.Nonempty := hB.image π
      have hABq_eq : Aq + Bq = (A + B).image π := by
        ext q
        simp only [Aq, Bq, Finset.mem_add, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add π a b⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, (map_add π a b).symm⟩
      have hK_gt1 : 1 < (subFinset K).card := by
        have h0 : (0 : G) ∈ subFinset K := zero_mem_subFinset K
        have hex : ∃ g ∈ K, g ≠ 0 := by
          by_contra hall; push Not at hall
          apply hKbot; rw [eq_bot_iff]; intro g hg; exact AddSubgroup.mem_bot.mpr (hall g hg)
        obtain ⟨g, hg, hne⟩ := hex
        exact Finset.one_lt_card.mpr ⟨0, h0, g, mem_subFinset.mpr hg, hne.symm⟩
      have hAB_card : (A + B).card = (Aq + Bq).card * (subFinset K).card := by
        have h1 := card_add_subFinset_eq_mul_image (A + B) K
        rw [add_subFinset_eq_self le_rfl, ← hABq_eq] at h1
        exact h1
      have hABq_lt : (Aq + Bq).card < (A + B).card := by
        have hpos : 0 < (Aq + Bq).card := Finset.card_pos.mpr (hAq_ne.add hBq_ne)
        rw [hAB_card]
        nlinarith
      have hAq_le : Aq.card ≤ A.card := Finset.card_image_le
      have hlt_n : (Aq + Bq).card + Aq.card < n := by omega
      have hIH := ih ((Aq + Bq).card + Aq.card) hlt_n (G ⧸ K) Aq Bq hAq_ne hBq_ne le_rfl
      have hstab_q : finsetStab (Aq + Bq) = ⊥ := by
        rw [hABq_eq]; exact finsetStab_image_quotient_eq_bot (A + B)
      have hsub_bot : subFinset (finsetStab (Aq + Bq)) = {0} := by
        ext x; rw [mem_subFinset, hstab_q, AddSubgroup.mem_bot, Finset.mem_singleton]
      have hAq_add : Aq + subFinset (finsetStab (Aq + Bq)) = Aq := by
        rw [hsub_bot]; ext x; simp [Finset.mem_add]
      have hBq_add : Bq + subFinset (finsetStab (Aq + Bq)) = Bq := by
        rw [hsub_bot]; ext x; simp [Finset.mem_add]
      rw [hAq_add, hBq_add, hsub_bot, Finset.card_singleton] at hIH
      rw [card_add_subFinset_eq_mul_image A K, card_add_subFinset_eq_mul_image B K, hAB_card]
      have hK_pos : 0 < (subFinset K).card := card_subFinset_pos K
      change Aq.card * (subFinset K).card + Bq.card * (subFinset K).card ≤
        (Aq + Bq).card * (subFinset K).card + (subFinset K).card
      nlinarith

/-- **Kneser's Addition Theorem** for finite additive abelian groups:
for nonempty finite subsets `A, B ⊆ G` and `K = finsetStab (A + B)`,
`#(A + K) + #(B + K) ≤ #(A + B) + #K`. -/
theorem kneser_addition {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + subFinset (finsetStab (A + B))).card +
      (B + subFinset (finsetStab (A + B))).card ≤
      (A + B).card + (subFinset (finsetStab (A + B))).card :=
  kneser_aux ((A + B).card + A.card) G A B hA hB le_rfl

/-- Weak form of Kneser's addition theorem: `#A + #B ≤ #(A + B) + #K`. -/
theorem kneser_addition_weak {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + (subFinset (finsetStab (A + B))).card := by
  have h := kneser_addition hA hB
  have h1 : A.card ≤ (A + subFinset (finsetStab (A + B))).card :=
    Finset.card_le_card (subset_add_subFinset A _)
  have h2 : B.card ≤ (B + subFinset (finsetStab (A + B))).card :=
    Finset.card_le_card (subset_add_subFinset B _)
  omega

end ClassicalSchur
