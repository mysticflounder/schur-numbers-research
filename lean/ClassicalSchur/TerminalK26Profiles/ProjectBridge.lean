/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Bridge
import ClassicalSchur.TerminalInsert546

/-! Optional adapters to the project's sum-free, free-site, maximality and blocked-word APIs. -/
namespace OddAudit
open Finset ClassicalSchur
open ClassicalSchur.TerminalInsert546 ClassicalSchur.TerminalSaturation546

theorem exists_odd_free (hno : NoOddPartition)
    (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hodd : (B.filter fun x => x % 2 = 1).card = 19)
    (hs : SF B) :
    ∃ z ∈ free B, z % 2 = 1 := by
  obtain ⟨z, hz, ho, hu⟩ := uncovered_odd hno B hB h546 hcard hodd
  obtain ⟨hl, hh⟩ := mem_Icc.mp hz
  exact ⟨z, (coverage B hB hs z hl (by omega)).resolve_right hu, ho⟩

theorem no_maximal_odd (hno : NoOddPartition)
    (B : Finset ℕ) (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    (B.filter fun x => x % 2 = 1).card ≠ 19 := by
  intro hodd
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun _ hx => mem_Icc.mp (hm.1.1 hx)
  obtain ⟨z, hz, _⟩ := exists_odd_free hno B hB h546 hcard hodd hm.1.2
  obtain ⟨hi, hn, hs⟩ := mem_free.mp hz
  exact hn (hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B) (mem_insert_self _ _))

/-- The low and high odd counts are the first and third fields of the project's profile. -/
theorem no_maximal_odd_split (hno : NoOddPartition)
    (B : Finset ℕ) (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    ((B.erase 546).filter fun x => x < 273 ∧ x % 2 = 1).card +
      ((B.erase 546).filter fun x => 273 < x ∧ x % 2 = 1).card ≠ 19 := by
  have hmid : 273 ∉ B := fun h => hm.1.2 273 h 273 h h546
  let O := B.filter fun x => x % 2 = 1
  have hl : O.filter (fun x => x < 273) =
      (B.erase 546).filter (fun x => x < 273 ∧ x % 2 = 1) := by
    ext x
    simp only [O, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hb, ho⟩, hx⟩
      exact ⟨⟨by omega, hb⟩, hx, ho⟩
    rintro ⟨⟨_, hb⟩, hx, ho⟩
    exact ⟨⟨hb, ho⟩, hx⟩
  have hh : O.filter (fun x => ¬x < 273) =
      (B.erase 546).filter (fun x => 273 < x ∧ x % 2 = 1) := by
    ext x
    simp only [O, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hb, ho⟩, hx⟩
      have hn : x ≠ 273 := by rintro rfl; exact hmid hb
      exact ⟨⟨by omega, hb⟩, by omega, ho⟩
    rintro ⟨⟨_, hb⟩, hx, ho⟩
    exact ⟨⟨hb, ho⟩, by omega⟩
  rw [← hl, ← hh, card_filter_add_card_filter_not]
  exact no_maximal_odd hno B h546 hcard hm

end OddAudit
