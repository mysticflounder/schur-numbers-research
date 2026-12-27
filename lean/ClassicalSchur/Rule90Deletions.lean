/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90DeletionModular
import ClassicalSchur.Rule90Near

/-!
# Eight necessary sites for a shared exclusion

The two near-word restrictions and six modular colourings in
`research/rule90-546/intersection.md` give eight separate deletion witnesses.
-/

namespace ClassicalSchur.Rule90

/-- Any subset of D without a proper five-colouring must contain these sites. -/
def requiredSites : Finset ℕ := {8, 16, 137, 145, 161, 278, 294, 310}

theorem requiredSites_card : requiredSites.card = 8 := by decide

theorem requiredSites_subset : requiredSites ⊆ D := by
  intro i hi
  rw [mem_D]
  simp only [requiredSites, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem deletion_card (i : ℕ) (hi : i ∈ requiredSites) : (D.erase i).card = 374 :=
  card_D_erase (requiredSites_subset hi)

/-- Each of the eight deletions admits a proper five-colouring. -/
theorem deletion_colourable (i : ℕ) (hi : i ∈ requiredSites) :
    ∃ c, Proper (D.erase i) c := by
  simp only [requiredSites, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨near, near_erase 8 (by decide)⟩
  · exact ⟨near, near_erase 16 (by decide)⟩
  · exact erase137
  · exact erase145
  · exact erase161
  · exact erase278
  · exact erase294
  · exact erase310

/-- The eight witnesses restrict to any subset missing the corresponding site. -/
theorem requiredSites_of_noFive {S : Finset ℕ} (hS : S ⊆ D)
    (hn : ¬ ∃ c, Proper S c) : requiredSites ⊆ S := by
  intro i hi
  by_contra h
  obtain ⟨c, hc⟩ := deletion_colourable i hi
  have sub : S ⊆ D.erase i := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact h hx, hS hx⟩
  exact hn ⟨c, fun x hx y hy hz => hc x (sub hx) y (sub hy) (sub hz)⟩

end ClassicalSchur.Rule90
