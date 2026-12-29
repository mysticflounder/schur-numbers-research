/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.CapBase

namespace Capacity26
open Finset

private def u (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  2 * f x + 2 * f (546-x) + (if x%2 = 0 then 2 * f (x/2) else 0) + f (2*x)

private def v (f : ℕ → ℕ) (x y : ℕ) : ℕ :=
  f (x+y) + f (Nat.dist x y)

private def total (A : Finset ℕ) (f : ℕ → ℕ) : ℕ :=
  (∑ x ∈ A, u f x) + ∑ x ∈ A, ∑ y ∈ A, v f x y

private theorem total_add (A : Finset ℕ) (f g : ℕ → ℕ) :
    total A (fun z => f z + g z) = total A f + total A g := by
  have hu (x : ℕ) : u (fun z => f z + g z) x = u f x + u g x := by
    simp only [u]
    split <;> omega
  have hv (x y : ℕ) : v (fun z => f z + g z) x y = v f x y + v g x y := by
    simp only [v]
    omega
  simp only [total, hu, hv, sum_add_distrib]
  omega

private theorem part {A : Finset ℕ} (f : ℕ → ℕ) {x : ℕ} (hx : x ∈ A) :
    f x ≤ ∑ y ∈ A, f y := by
  rw [← sum_erase_add A f hx]
  omega

private theorem parts {A : Finset ℕ} (f : ℕ → ℕ) {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    f x + f y ≤ ∑ z ∈ A, f z := by
  have he : x ∈ A.erase y := mem_erase.mpr ⟨hne,hx⟩
  have h := part f he
  rw [← sum_erase_add A f hy]
  omega

private theorem single_hit {A : Finset ℕ} {f : ℕ → ℕ} {x : ℕ} (hx : x ∈ A)
    (h : 2 ≤ u f x) : 2 ≤ total A f := by
  have := part (u f) hx
  unfold total
  omega

private theorem pair_hit {A : Finset ℕ} {f : ℕ → ℕ} {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (h : 1 ≤ v f x y) :
    2 ≤ total A f := by
  have hr := parts (fun w => ∑ t ∈ A, v f w t) hx hy hne
  have h₁ := part (v f x) hy
  have h₂ := part (v f y) hx
  have sym : v f y x = v f x y := by
    unfold v
    rw [Nat.add_comm y x, Nat.dist_comm y x]
  unfold total
  omega

private theorem diag_hit {A : Finset ℕ} {f : ℕ → ℕ} {x : ℕ}
    (hx : x ∈ A) (h : 1 ≤ f (2*x)) : 2 ≤ total A f := by
  have hu := part (u f) hx
  have hv := part (v f x) hx
  have hs := part (fun w => ∑ y ∈ A, v f w y) hx
  have hu' : 1 ≤ u f x := by unfold u; omega
  have hv' : 1 ≤ v f x x := by
    unfold v
    rw [show x+x = 2*x by omega]
    omega
  unfold total
  omega

private def atom (z t : ℕ) := if t = z then 1 else 0

private theorem cover_hit {B : Finset ℕ} (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    {z : ℕ} (hz : 1 ≤ z) (ht : z ≤ 545) (hn : z ≠ 273) (hc : Covered B z) :
    2 ≤ total (B.erase 546) (atom z) := by
  have atz : atom z z = 1 := by simp [atom]
  rcases hc with hb | ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩ | hb
  · apply single_hit (x := z) (mem_erase.mpr ⟨by omega,hb⟩)
    unfold u
    omega
  · have h₁ := hB a ha
    have h₂ := hB b hb
    have ha' : a ∈ B.erase 546 := mem_erase.mpr ⟨by omega,ha⟩
    have hb' : b ∈ B.erase 546 := mem_erase.mpr ⟨by omega,hb⟩
    by_cases e : a = b
    · apply diag_hit ha'
      rw [show 2*a = z by omega, atz]
    · apply pair_hit ha' hb' e
      unfold v
      rw [hab, atz]
      omega
  · have h₂ := hB b hb
    have ha' : a ∈ B.erase 546 := mem_erase.mpr ⟨by omega,ha⟩
    by_cases e : b = 546
    · apply single_hit ha'
      unfold u
      rw [show 546-a = z by omega, atz]
      omega
    · have hb' : b ∈ B.erase 546 := mem_erase.mpr ⟨e,hb⟩
      apply pair_hit ha' hb' (by omega)
      unfold v
      rw [Nat.dist_eq_sub_of_le (by omega : a ≤ b), show b-a = z by omega, atz]
      omega
  · apply single_hit (x := 2*z) (mem_erase.mpr ⟨by omega,hb⟩)
    unfold u
    rw [ite_eq_left (show (2*z)%2 = 0 by omega), show 2*z/2 = z by omega, atz]
    omega

private def ind (S : Finset ℕ) (z : ℕ) : ℕ := if z ∈ S then 1 else 0

private theorem cover_sum (A S : Finset ℕ)
    (hc : ∀ z ∈ S, 2 ≤ total A (atom z)) : 2 * S.card ≤ total A (ind S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have he : ind (insert x S) = fun z => atom x z + ind S z := by
      funext z
      by_cases h : z = x
      · subst z
        simp [ind, atom, hx]
      · simp [ind, atom, h]
    have h₁ := hc x (mem_insert_self x S)
    have h₂ := ih (fun z hz => hc z (mem_insert_of_mem hz))
    rw [he, total_add, card_insert_of_notMem hx]
    omega

private def site (h : Bool) (p i : ℕ) : ℕ :=
  if h then 274 + 2*i + p
  else if i < 136 then 2 + 2*i - p else 2 + 2*i + p

private theorem site_inj (h : Bool) {p : ℕ} (hp : p ≤ 1) :
    Function.Injective (site h p) := by
  intro i j he
  cases h <;> simp [site] at he
  · split at he <;> split at he <;> omega
  · omega

private theorem site_mark (h : Bool) {p i : ℕ} (hp : p ≤ 1)
    (hi : i < if h then 136 else 272) : mark h p (site h p i) = 1 := by
  cases h <;> simp [mark, site] at *
  · split <;> omega
  · omega

/-- Every covered target contributes at least two units. The diagonal term in
    one supplies the second unit for a sum with equal summands. -/
theorem need (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 545 → z ≠ 273 → Covered B z)
    (h : Bool) (p : ℕ) (hp : p ≤ 1) :
    (if h then 272 else 544) ≤ hits h p (B.erase 546) := by
  let S := (range 546).filter (fun z => mark h p z = 1)
  have hm (z : ℕ) : mark h p z = 1 ↔
      (if h then 274 else 1) ≤ z ∧ z ≤ 545 ∧ z ≠ 273 ∧ z % 2 = p := by
    simp [mark]
  have hs (z : ℕ) : z ∈ S ↔ mark h p z = 1 := by
    simp only [S, mem_filter, mem_range]
    constructor
    · exact And.right
    · intro hmark
      have := (hm z).mp hmark
      exact ⟨by omega, hmark⟩
  have hmark : ind S = mark h p := by
    funext z
    simp only [ind, hs, hm]
    rfl
  have hsum : 2 * S.card ≤ total (B.erase 546) (ind S) := by
    apply cover_sum
    intro z hz
    have hh := (hm z).mp ((hs z).mp hz)
    have hz₁ : 1 ≤ z := by split at hh <;> omega
    exact cover_hit hB hz₁ hh.2.1 hh.2.2.1 (hc z hz₁ hh.2.1 hh.2.2.1)
  let T := range (if h then 136 else 272)
  have hsub : T.image (site h p) ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact (hs _).mpr (site_mark h hp (mem_range.mp hi))
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ (site_inj h hp), show T.card = _ from card_range _] at hcard
  rw [hmark] at hsum
  change (if h then 272 else 544) ≤ total (B.erase 546) (mark h p)
  cases h <;> simp at hcard ⊢ <;> omega

end Capacity26
