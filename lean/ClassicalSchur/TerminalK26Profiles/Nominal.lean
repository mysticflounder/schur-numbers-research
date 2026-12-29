/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.CapJoin
import ClassicalSchur.TerminalK26Profiles.CapProject
import ClassicalSchur.TerminalK26Profiles.ClassicalCase

namespace Capacity26
open Finset ClassicalSchur
open ClassicalSchur.TerminalInsert546 ClassicalSchur.TerminalSaturation546
open ClassicalSchur.TerminalK26Coverage

theorem maximal1100 (B : Finset ℕ) (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    remaining.length = 1100 ∧ ∃ q r s, (q,r,s) ∈ remaining ∧ Profile B q r s :=
  ⟨count_remaining, project26 keepSound OddAudit.maximal_excludes_19_split B h546 hcard hm⟩

end Capacity26
