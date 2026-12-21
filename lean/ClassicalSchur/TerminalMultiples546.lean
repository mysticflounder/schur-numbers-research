/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ColourPresence
import ClassicalSchur.MixedPairCore
import Mathlib.Tactic

/-!
# Terminal sites in scaled prefixes

These results use the open five-colour upper-bound input `NoFive`.
-/

namespace ClassicalSchur.TerminalMultiples546

open MixedPairCore

/-- Under `NoFive`, every scaled 161-prefix in range contains a terminal site. -/
theorem terminal_in_scaled_prefix {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) {d : Nat} (hd : 0 < d) (hbound : 161 * d ≤ 546) :
    ∃ j, 1 ≤ j ∧ j ≤ 161 ∧ c (j * d) = c 546 := by
  obtain ⟨j, hj⟩ := ColourPresence.colour_occurs (n := 161) (c := fun i ↦ c (i * d))
    (i := c 546) le_rfl (by
      intro a b ha hb hab
      have hmul := Nat.mul_le_mul_right d hab
      rw [Nat.add_mul] at hmul
      simpa only [Nat.add_mul] using hc (a * d) (b * d)
        (Nat.mul_pos ha hd) (Nat.mul_pos hb hd) (by omega)) (by
      intro f
      by_contra! h
      exact hfive f fun a b ha hb hab he ↦ h a b ha hb hab he.1 he.2)
  exact ⟨j, by simpa only [TwoColourCore.colour, decide_eq_true_eq] using hj⟩

/-- Every proper colouring has a terminal-colour even site at most 322,
conditional on the open five-colour input. -/
theorem terminal_even_le_322 {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) :
    ∃ x, 1 ≤ x ∧ x ≤ 322 ∧ 2 ∣ x ∧ c x = c 546 := by
  obtain ⟨j, hj, hj', he⟩ := terminal_in_scaled_prefix hc hfive (d := 2)
    (by decide) (by decide)
  exact ⟨j * 2, by omega, by omega, ⟨j, by omega⟩, he⟩

end ClassicalSchur.TerminalMultiples546
