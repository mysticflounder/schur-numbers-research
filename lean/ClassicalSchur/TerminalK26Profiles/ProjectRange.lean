/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Range
import ClassicalSchur.TerminalInsert546

/-! Optional project adapters for the odd-site range theorem. -/
namespace OddAudit
open Finset ClassicalSchur
open ClassicalSchur.TerminalInsert546 ClassicalSchur.TerminalSaturation546

theorem maximal_odd_range (hno : NoOddPartition)
    (B : Finset ℕ) (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    let o := (B.filter fun x => x % 2 = 1).card
    7 ≤ o ∧ o ≤ 18 := by
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun _ hx => mem_Icc.mp (hm.1.1 hx)
  refine odd_range hno B hB h546 hcard ?_
  intro z hl hu _
  apply (coverage B hB hm.1.2 z hl hu).resolve_left
  intro hz
  obtain ⟨hi, hn, hs⟩ := mem_free.mp hz
  exact hn (hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B) (mem_insert_self _ _))

end OddAudit
