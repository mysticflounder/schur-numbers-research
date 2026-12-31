/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import SchurBounds.SchurFourCompact.FirstUse
import SchurBounds.SchurFourCompact.Witness
import SchurBounds.SchurFourCompact.Chunk0
import SchurBounds.SchurFourCompact.Chunk1
import SchurBounds.SchurFourCompact.Chunk2
import SchurBounds.SchurFourCompact.Chunk3
import SchurBounds.SchurFourCompact.Chunk4
import SchurBounds.SchurFourCompact.Chunk5
import SchurBounds.SchurFourCompact.Chunk6
import SchurBounds.SchurFourCompact.Chunk7

/-!
# Self-contained direct-term proof of `S(4) = 44`

This is Adam McKenna's December 2026 compact Lean proof of the value
established in S. W. Golomb and L. D. Baumert, *Backtrack Programming*,
Journal of the ACM 12 (1965), 516–524. The port extracts just the
first-use normalization and the lower-bound witness needed by the proof.

Proves `not_schurColoring_four_fortyfive_compact : ∀ c : ℕ → Fin 4, ¬ SchurColoring 45 c`
and `schurNumber_four_compact : schurNumber 4 = 44` via a direct term-mode DPLL
refutation across 8 parallel modules (`Chunk0`–`Chunk7`), with zero `decide` on the search tree,
zero external SAT/LRAT certificate files, and standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace ClassicalSchur

open ClassicalSchur.SchurFourCompact

private theorem not_schurColoring_four_fortyfive_of_firstUse {c : ℕ → Fin 4}
    (hc : SchurColoring 45 c) (hf : FirstUse c 45) : False := by
  have h1 : c 1 = 0 := by
    have h0 := hf 0 (by decide)
    simp only [Finset.range_zero, Finset.sup_empty] at h0
    exact Fin.ext (Nat.eq_zero_of_le_zero h0)
  have h2 : c 2 = 1 := by
    have hlt := hf 1 (by decide)
    have hne : c 2 ≠ 0 := d_1 hc h1
    have hsup : (Finset.range 1).sup (fun x => (c (x + 1) : ℕ) + 1) = 1 := by simp [h1]
    rw [hsup] at hlt
    change (c 2).val ≤ 1 at hlt
    have hne0 : (c 2).val ≠ 0 := fun h => hne (Fin.ext h)
    exact Fin.ext (by omega)
  have n3 : NoTwoBelow c 3 := ntb_base h1 h2
  exact cases4 (c 3)
    (fun h3 =>
      let n4 := ntb_step n3 (ne_0_2 h3)
      let h4 := force2 (t_1_3 hc h1 h3) (d_2 hc h2) (fu_4 hf n4)
      cases4 (c 8)
        (fun h8 => chunk0_contra hc hf h1 h2 h3 h8)
        (fun h8 => chunk1_contra hc hf h1 h2 h3 h8)
        (d_4 hc h4)
        (fun h8 => chunk2_contra hc hf h1 h2 h3 h8))
    (fun h3 =>
      let n4 := ntb_step n3 (ne_1_2 h3)
      cases4 (c 4)
        (fun h4 => chunk3_contra hc hf h1 h2 h3 h4)
        (d_2 hc h2)
        (fun h4 => chunk4_contra hc hf h1 h2 h3 h4)
        (fu_4 hf n4))
    (fun h3 =>
      cases4 (c 6)
        (fun h6 => chunk5_contra hc hf h1 h2 h3 h6)
        (fun h6 => chunk6_contra hc hf h1 h2 h3 h6)
        (d_3 hc h3)
        (fun h6 => chunk7_contra hc hf h1 h2 h3 h6))
    (fu_3 hf n3)

/-- **`S(4) ≤ 44` (compact direct-term proof).** No Schur 4-colouring of `[1, 45]` exists. -/
theorem not_schurColoring_four_fortyfive_compact : ∀ c : ℕ → Fin 4, ¬ SchurColoring 45 c := by
  intro c hc
  obtain ⟨π, hf'⟩ := exists_perm_firstUse c 45
  have hc' : SchurColoring 45 (π ∘ c) := fun x y hx hy hxy h1 h2 =>
    hc x y hx hy hxy (π.injective h1) (π.injective h2)
  exact not_schurColoring_four_fortyfive_of_firstUse hc' hf'

/-- **`S(4) = 44` (compact direct-term proof).** -/
theorem schurNumber_four_compact : schurNumber 4 = 44 := by
  unfold schurNumber
  refine le_antisymm (csSup_le' ?_)
    (le_csSup (bddAbove_schurColoring 4) ⟨schurColouring44, schurColoring_schurColouring44⟩)
  rintro N ⟨c, hc⟩
  by_contra hN
  exact not_schurColoring_four_fortyfive_compact c (hc.mono (by omega))

end ClassicalSchur
