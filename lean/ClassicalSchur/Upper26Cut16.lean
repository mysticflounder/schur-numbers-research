/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

/-! Fixed q = 16 affine minorants from two selector profiles in
the size-26 terminal argument. -/
namespace ClassicalSchur.Upper26Cut16
open ClassicalSchur.Upper26Cuts

def low1 : Fin 9 → ℤ := fun i => (#[11,22,33,44,55,66,77,88,99] : Array ℤ)[i.val]!
def high1 : Fin 16 → ℤ := fun i => (#[109,120,131,142,153,164,175,186,197,208,219,230,241,252,263,274] : Array ℤ)[i.val]!
def low2 : Fin 9 → ℤ := fun i => (#[6,12,18,24,30,36,42,48,54] : Array ℤ)[i.val]!
def high2 : Fin 16 → ℤ := fun i => (#[60,66,73,79,86,92,99,105,112,118,125,131,242,260,267,273] : Array ℤ)[i.val]!

def profiles : List ((Fin 9 → ℤ) × (Fin 16 → ℤ)) := [(low1, high1), (low2, high2)]

def expected : Coeff 9 16 := fun k => match k with
  | none => 92646
  | some (.inl i) => (#[-1,-3,-4,-6,-8,-11,-14,-17,-20] : Array ℤ)[i.val]!
  | some (.inr i) => (#[30,26,22,18,15,12,9,6,3,0,-3,-6,0,-2,-4,-6] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  decide +kernel

/-- The q = 16 vector lower-bounds twice the pair loss. -/
theorem bound (low : Fin 9 → ℤ) (high : Fin 16 → ℤ) :
    evalCoeff low high expected ≤ 2 * pairLoss low high := by
  have h := profileListCoeffs_bound low high profiles
  rw [coefficients] at h
  simpa [profiles] using h

end ClassicalSchur.Upper26Cut16
