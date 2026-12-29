/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Done
import ClassicalSchur.TerminalK26Profiles.ProjectRange
import ClassicalSchur.TerminalK26Profiles.ProjectBridge

namespace OddAudit
open Finset ClassicalSchur
open ClassicalSchur.TerminalInsert546 ClassicalSchur.TerminalSaturation546

theorem maximal_range_26 (B : Finset ℕ) (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    let o := (B.filter fun x => x % 2 = 1).card
    7 ≤ o ∧ o ≤ 18 :=
  maximal_odd_range impossible_odd B h546 hcard hm

theorem maximal_excludes_19_split (B : Finset ℕ) (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    ((B.erase 546).filter fun x => x < 273 ∧ x % 2 = 1).card +
      ((B.erase 546).filter fun x => 273 < x ∧ x % 2 = 1).card ≠ 19 :=
  no_maximal_odd_split impossible_odd B h546 hcard hm

end OddAudit
