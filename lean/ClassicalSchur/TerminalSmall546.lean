/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalHigh546

/-!
# The size-25 branch as a statement about one set

`NoMaximal25` mentions neither colourings nor rigidity. A finite certificate
for it discharges `TerminalTwo546.Small`. See
`research/obstruction-closure-matrix/small-certificate/README.md`.
-/

namespace ClassicalSchur.TerminalSmall546
open Finset TerminalInsert546 TerminalClosure546

/-- No covered sum-free set of size 25 containing 546 has a member in [274,545].
This is the obligation left to the finite certificate. -/
def NoMaximal25 : Prop :=
  ∀ B : Finset ℕ, B.card = 25 → (∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) → 546 ∈ B →
    SF B →
    (∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) →
    (∃ z ∈ Icc 274 545, z ∈ B) → False

theorem small_of_noMaximal25 (h : NoMaximal25) : TerminalTwo546.Small := by
  intro d hd ho hk _ _
  exact h (terminal d) hk (terminal_bounds d)
    (mem_terminal d) (TerminalGrowth546.sf_terminal hd)
    (fun z hl hu => (ho.1 z hl hu).imp
      (fun he => TerminalSaturation546.mem_sites.mpr ⟨hl, hu, he⟩) id)
    (TerminalHigh546.high_of_saturated hd ho.1)

end ClassicalSchur.TerminalSmall546
