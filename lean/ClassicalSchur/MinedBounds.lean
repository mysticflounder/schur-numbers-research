/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.SixClosure

/-! Transfer of a Schur word to a triangle-free complete graph, and the
conditional five-colour deadline. -/

namespace ClassicalSchur.MinedBounds

/-- The difference colouring on vertices 0 through n has no monochromatic
triangle whenever c is a Schur colouring of [1,n]. -/
theorem not_triangleRamsey_of_schurColoring {k n : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring n c) : ¬ TriangleRamsey k (n + 1) := by
  intro hR
  let V := Finset.range (n+1)
  let K := Finset.range k
  let g : ℕ → ℕ → ℕ := fun x y => (c (y-x)).val
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,h1,h2⟩ := hR V K g (by simp [K])
    (by simp [V]) (by intro x hx y hy hxy; simp [K,g])
  have hxz : z-x ≤ n := by
    have hz' : z < n+1 := Finset.mem_range.mp hz
    omega
  have heq : (y-x)+(z-y) = z-x := by omega
  have hcol1 : c (y-x) = c (z-y) := Fin.ext h1
  have hcol2 : c (z-x) = c (y-x) := (Fin.ext h2).symm
  apply hc (y-x) (z-y) (by omega) (by omega) (by omega) hcol1
  simpa [heq] using hcol2

/-- The public 545-word gives a six-colour graph with 546 vertices and no
monochromatic triangle. -/
theorem no_triangleRamsey_six_546 : ¬ TriangleRamsey 6 546 := by
  obtain ⟨c,hc⟩ := BlueprintS6.exists_schurColoring545
  exact not_triangleRamsey_of_schurColoring hc

/-- The corresponding weaker bound follows by restriction. -/
theorem no_triangleRamsey_six_539 : ¬ TriangleRamsey 6 539 := by
  obtain ⟨c,hc⟩ := BlueprintS6.exists_schurColoring545
  have h : SchurColoring 538 c := hc.mono (by decide)
  exact not_triangleRamsey_of_schurColoring h

/-- Numerical consequences of the two cited growth bounds. The growth
bounds themselves are hypotheses and are not established here. -/
theorem published_growth_consequences
    (h2 : ∀ k, 10 * schurNumber k + 2 ≤ schurNumber (k + 2))
    (h5 : ∀ k, 380 * schurNumber k + 148 ≤ schurNumber (k + 5)) :
    5382 ≤ schurNumber 8 ∧ 204588 ≤ schurNumber 11 ∧
      2045882 ≤ schurNumber 13 := by
  have h6 := schurNumber_six_lower
  have h8 := h2 6
  have h11 := h5 6
  have h13 := h2 11
  norm_num only at h8 h11 h13
  omega

/-- Conditional on the open no-five-colouring input, every colour appears
by site 161 in any proper six-colouring of a longer initial interval. -/
theorem deadline161 (h5 : MixedPairCore.NoFive) {n : ℕ} (hn : 161 ≤ n)
    {c : ℕ → Fin 6} (hc : MixedPairCore.Proper n c) (i : Fin 6) :
    ∃ x, 1 ≤ x ∧ x ≤ 161 ∧ c x = i := by
  classical
  by_contra! h
  let f : ℕ → Fin 5 := fun x => ColourPresence.encode i (c x)
  have avoid {x : ℕ} (hx : 1 ≤ x) (hxn : x ≤ 161) : c x ≠ i := h x hx hxn
  apply h5 f
  intro x y hx hy hxy hmono
  have e1 := ColourPresence.encode_injective (avoid hx (by omega))
    (avoid hy (by omega)) hmono.1
  have e2 := ColourPresence.encode_injective (avoid hy (by omega))
    (avoid (by omega) hxy) hmono.2
  exact hc x y hx hy (by omega) ⟨e1,e2⟩

end ClassicalSchur.MinedBounds
