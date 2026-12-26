/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.G00
import ClassicalSchur.Upper26Cut15.G01
import ClassicalSchur.Upper26Cut15.G02
import ClassicalSchur.Upper26Cut15.G03
import ClassicalSchur.Upper26Cut15.G04
import ClassicalSchur.Upper26Cut15.G05
import ClassicalSchur.Upper26Cut15.G06
import ClassicalSchur.Upper26Cut15.G07
import ClassicalSchur.Upper26Cut15.G08
import ClassicalSchur.Upper26Cut15.G09
import ClassicalSchur.Upper26Cut15.G10
import ClassicalSchur.Upper26Cut15.G11
import ClassicalSchur.Upper26Cut15.G12
import ClassicalSchur.Upper26Cut15.G13
import ClassicalSchur.Upper26Cut15.G14
import ClassicalSchur.Upper26Cut15.G15

/-!
# Fixed q = 15 cut certificate

The profiles select affine cuts. Each imported shard checks one coefficient
vector by kernel reduction. Group certificates add these vectors.
-/
namespace ClassicalSchur.Upper26Cut15
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  Upper26CutShard.G00.profiles ++
    Upper26CutShard.G01.profiles ++
    Upper26CutShard.G02.profiles ++
    Upper26CutShard.G03.profiles ++
    Upper26CutShard.G04.profiles ++
    Upper26CutShard.G05.profiles ++
    Upper26CutShard.G06.profiles ++
    Upper26CutShard.G07.profiles ++
    Upper26CutShard.G08.profiles ++
    Upper26CutShard.G09.profiles ++
    Upper26CutShard.G10.profiles ++
    Upper26CutShard.G11.profiles ++
    Upper26CutShard.G12.profiles ++
    Upper26CutShard.G13.profiles ++
    Upper26CutShard.G14.profiles ++
    Upper26CutShard.G15.profiles

def expected : Coeff 10 15 := fun k => match k with
  | none => 11761860
  | some (.inl i) => (#[-238,-299,-546,-828,-1139,-1388,-1585,-1853,-2281,-2563] : Array ℤ)[i.val]!
  | some (.inr i) => (#[3570,3060,2555,2048,1604,1308,1183,976,598,336,195,130,8,-217,-598] : Array ℤ)[i.val]!

private theorem append_profiles {p q : ℕ} (a b : List ((Fin p → ℤ) × (Fin q → ℤ))) :
    profileListCoeffs (a ++ b) = profileListCoeffs a + profileListCoeffs b := by
  simp [profileListCoeffs, List.map_append, List.sum_append]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profiles, append_profiles,
    Upper26CutShard.G00.coefficients,
    Upper26CutShard.G01.coefficients,
    Upper26CutShard.G02.coefficients,
    Upper26CutShard.G03.coefficients,
    Upper26CutShard.G04.coefficients,
    Upper26CutShard.G05.coefficients,
    Upper26CutShard.G06.coefficients,
    Upper26CutShard.G07.coefficients,
    Upper26CutShard.G08.coefficients,
    Upper26CutShard.G09.coefficients,
    Upper26CutShard.G10.coefficients,
    Upper26CutShard.G11.coefficients,
    Upper26CutShard.G12.coefficients,
    Upper26CutShard.G13.coefficients,
    Upper26CutShard.G14.coefficients,
    Upper26CutShard.G15.coefficients]
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem profile_count : profiles.length = 255 := by
  decide +kernel

/-- The certified q = 15 affine vector is a lower bound for 255 times
 the pair loss for every pair of lists. -/
theorem bound (low : Fin 10 → ℤ) (high : Fin 15 → ℤ) :
    evalCoeff low high expected ≤ 255 * pairLoss low high := by
  have h := profileListCoeffs_bound low high profiles
  rw [coefficients, profile_count] at h
  exact h

end ClassicalSchur.Upper26Cut15
