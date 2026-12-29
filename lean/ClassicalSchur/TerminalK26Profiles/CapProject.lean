/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.CapScreen
import ClassicalSchur.TerminalK26Coverage
import ClassicalSchur.TerminalHigh546

/-! Apply a capacity screen and a separate odd-count exclusion to the project's
maximal terminal sets. Both inputs are explicit arguments of each theorem. -/

namespace Capacity26
open Finset ClassicalSchur
open ClassicalSchur.TerminalInsert546 ClassicalSchur.TerminalSaturation546
open ClassicalSchur.TerminalK26Coverage

private theorem covered_of_maximal {B : Finset ℕ}
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B)
    (z : ℕ) (hl : 1 ≤ z) (hu : z ≤ 545) : Covered B z := by
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun _ hx => mem_Icc.mp (hm.1.1 hx)
  rcases coverage B hB hm.1.2 z hl (by omega) with hf | hc
  · obtain ⟨hi, hn, hs⟩ := mem_free.mp hf
    exact (hn (hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B)
      (mem_insert_self _ _))).elim
  · exact hc

private theorem positive_of_profile {B : Finset ℕ} {q r s : ℕ}
    (h546 : 546 ∈ B) (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B)
    (hs : s ≤ q) (hp : Profile B q r s) : 1 ≤ q := by
  obtain ⟨z, hz, hzB⟩ := TerminalHigh546.high_of_maximal h546 hm
  obtain ⟨hl, hu⟩ := mem_Icc.mp hz
  have hzA : z ∈ B.erase 546 := mem_erase.mpr ⟨by omega, hzB⟩
  obtain ⟨_, _, ho, he⟩ := hp
  by_cases hzodd : z % 2 = 1
  · have hpos : 0 < ((B.erase 546).filter fun x => 273 < x ∧ x % 2 = 1).card :=
      card_pos.mpr ⟨z, mem_filter.mpr ⟨hzA, by omega, hzodd⟩⟩
    rw [ho] at hpos
    exact le_trans hpos hs
  · have hpos : 0 < ((B.erase 546).filter fun x => 273 < x ∧ x % 2 = 0).card :=
      card_pos.mpr ⟨z, mem_filter.mpr ⟨hzA, by omega, by omega⟩⟩
    rw [he] at hpos
    exact le_trans hpos (Nat.sub_le q s)

section
variable
    (hkeep : ∀ B : Finset ℕ, (∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) → 546 ∈ B → 273 ∉ B →
      B.card = 26 → (∀ z : ℕ, 1 ≤ z → z ≤ 545 → z ≠ 273 → Covered B z) →
      ∀ q r s : ℕ, q ≤ 14 → 1 ≤ q → r ≤ 25 - q → s ≤ q → r + s ≠ 19 →
      ((B.erase 546).filter fun x => x < 273 ∧ x % 2 = 1).card = r →
      ((B.erase 546).filter fun x => x < 273 ∧ x % 2 = 0).card = 25 - q - r →
      ((B.erase 546).filter fun x => 273 < x ∧ x % 2 = 1).card = s →
      ((B.erase 546).filter fun x => 273 < x ∧ x % 2 = 0).card = q - s →
      (q, r, s) ∈ remaining)
    (h19 : ∀ B : Finset ℕ, 546 ∈ B → B.card = 26 →
      Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B →
      ((B.erase 546).filter fun x => x < 273 ∧ x % 2 = 1).card +
      ((B.erase 546).filter fun x => 273 < x ∧ x % 2 = 1).card ≠ 19)
include hkeep h19

/-- Every maximal 26-set containing 546 realizes a surviving profile. -/
theorem project26 (B : Finset ℕ) (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    ∃ q r s, (q, r, s) ∈ remaining ∧ Profile B q r s := by
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun _ hx => mem_Icc.mp (hm.1.1 hx)
  have hmid : 273 ∉ B := fun hx => hm.1.2 273 hx 273 hx h546
  by_contra hnone
  apply maximal26_cases B hcard h546 hm
  intro q r s hq hr hs hp
  refine hnone ⟨q, r, s, ?_, hp⟩
  have hpos := positive_of_profile h546 hm hs hp
  obtain ⟨hlo, hle, hho, hhe⟩ := hp
  have hodd := h19 B h546 hcard hm
  rw [hlo, hho] at hodd
  exact hkeep B hB h546 hmid hcard (fun z hl hu _ => covered_of_maximal hm z hl hu)
    q r s hq hpos hr hs hodd hlo hle hho hhe

end
end Capacity26
