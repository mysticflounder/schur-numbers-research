/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Resolve
import ClassicalSchur.TerminalK26Profiles.Range

namespace OddAudit
open Finset

/-- Every such sum-free set has an individually admissible odd insertion. -/
theorem insert_odd_26 (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hodd : (B.filter fun x => x % 2 = 1).card = 19)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) :
    ∃ z ∈ Icc 1 545, z % 2 = 1 ∧ z ≠ 273 ∧ z ∉ B ∧
      ∀ x ∈ insert z B, ∀ y ∈ insert z B, x + y ∉ insert z B :=
  odd_insertion impossible_odd B hB h546 hcard hodd hs

/-- The range uses only coverage of odd sites. -/
theorem range_odd_26 (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z % 2 = 1 → CoveredAt B z) :
    let o := (B.filter fun x => x % 2 = 1).card
    7 ≤ o ∧ o ≤ 18 :=
  odd_range impossible_odd B hB h546 hcard hc

end OddAudit
