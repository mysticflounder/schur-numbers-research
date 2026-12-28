/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Count
import ClassicalSchur.Rule90Deletions
import ClassicalSchur.Rule90Distance
import ClassicalSchur.Rule90Joint
import ClassicalSchur.Rule90Map
import ClassicalSchur.Rule90Pairs
import ClassicalSchur.Rule90Pins
import ClassicalSchur.Rule90Second
import ClassicalSchur.Rule90Signed

/-! The 34 Rule 90 complements in `research/rule90-546/intersection.md`.
The formula for each member of the family is the input to the intersection proof. -/

namespace ClassicalSchur.Rule90

/-- Membership in the closed-form family for IDs 6 through 39. -/
def terminal (i x : ℕ) : Prop :=
  (x ≤ 8*(i+29) ∧ (x%8 = 2 ∨ x%8 = 3)) ∨
  (8*(i+29) < x ∧ (x%8 = 1 ∨ x%8 = 2))

/-- Taking all 34 complements yields exactly the domain used by the proofs. -/
theorem intersection_eq (x : ℕ) :
    x ∈ D ↔ 1 ≤ x ∧ x ≤ 546 ∧ ∀ i : ℕ, 6 ≤ i → i ≤ 39 → ¬terminal i x := by
  rw [mem_D]
  unfold terminal
  constructor
  · rintro ⟨h, k, r⟩
    refine ⟨h, by omega, ?_⟩
    intro i hi hu
    omega
  · rintro ⟨h, k, r⟩
    have a := r 6 (by decide) (by decide)
    have b := r 39 (by decide) (by decide)
    omega

/-- A five-colouring of any one full complement restricts to D. -/
theorem restrict_to_intersection {S : Finset ℕ} {i : ℕ} (hi : 6 ≤ i) (hu : i ≤ 39)
    (hS : ∀ x, 1 ≤ x → x ≤ 546 → ¬terminal i x → x ∈ S)
    {c : ℕ → Fin 5} (hc : Proper S c) : Proper D c := by
  have hsub : D ⊆ S := by
    intro x hx
    obtain ⟨h,k,r⟩ := (intersection_eq x).mp hx
    exact hS x h k (r i hi hu)
  exact fun x hx y hy hz => hc x (hsub hx) y (hsub hy) (hsub hz)

/-- Filling a deleted site while restoring properness requires at least 45
changes among the retained sites. -/
theorem retained_distance_ge {c : ℕ → Fin 5} (hc : Proper D c) (i : ℕ) :
    45 ≤ ((D.erase i).filter fun x => c x ≠ near x).card := by
  let K := (D.erase i).filter fun x => c x ≠ near x
  have sub : (D.filter fun x => c x ≠ near x) ⊆ insert i K := by
    intro x hx
    obtain ⟨hd, hne⟩ := Finset.mem_filter.mp hx
    by_cases hi : x = i
    · simp [hi]
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi, hd⟩, hne⟩)
  have h := (distance_ge hc).trans ((Finset.card_le_card sub).trans (Finset.card_insert_le i K))
  change 45 ≤ K.card
  omega

end ClassicalSchur.Rule90
