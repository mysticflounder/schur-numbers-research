/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules

/-!
# A four-colouring through 44

This witness and its finite checker come from Adam McKenna's companion
formalization of the lower bound for the fourth Schur number.
-/

namespace ClassicalSchur

/-- Bool check of `SchurColoring N c`: no `x, y ≥ 1`, `x + y ≤ N` with
`c x = c y = c (x + y)`. -/
private def schurCheck {n : ℕ} (c : ℕ → Fin n) (N : ℕ) : Bool :=
  (List.range N).all fun x => (List.range (N - (x + 1))).all fun y =>
    !(c (x + 1) == c (y + 1) && c (x + 1 + (y + 1)) == c (x + 1))

/-- Soundness of `schurCheck`: an accepted colouring is a Schur colouring of
`[1, N]`. -/
private theorem schurColoring_of_schurCheck {n N : ℕ} {c : ℕ → Fin n} (h : schurCheck c N = true) :
    SchurColoring N c := by
  intro x y hx hy hxy hcol hsum
  simp only [schurCheck, List.all_eq_true, List.mem_range] at h
  have := h (x - 1) (by omega) (y - 1) (by omega)
  rw [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega] at this
  simp [hcol, hsum] at this

/-- An explicit Schur four-colouring of `[1, 44]` with colours numbered from zero. -/
def schurColouring44 : ℕ → Fin 4 := fun x =>
  Fin.ofNat 4 ([0, 1, 0, 2, 0, 2, 1, 1, 3, 3, 3, 3, 2, 3, 0, 3, 0, 1, 0, 2, 1, 2, 2, 1, 2, 0,
    1, 0, 3, 2, 3, 2, 1, 3, 3, 3, 1, 1, 2, 0, 2, 0, 1, 0].getD (x - 1) 0)

/-- `schurColouring44` is a Schur colouring of `[1, 44]` (kernel `decide`). -/
theorem schurColoring_schurColouring44 : SchurColoring 44 schurColouring44 :=
  schurColoring_of_schurCheck (by decide +kernel)

end ClassicalSchur
