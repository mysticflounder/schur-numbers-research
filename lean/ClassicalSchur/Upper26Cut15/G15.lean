/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P240
import ClassicalSchur.Upper26Cut15.P241
import ClassicalSchur.Upper26Cut15.P242
import ClassicalSchur.Upper26Cut15.P243
import ClassicalSchur.Upper26Cut15.P244
import ClassicalSchur.Upper26Cut15.P245
import ClassicalSchur.Upper26Cut15.P246
import ClassicalSchur.Upper26Cut15.P247
import ClassicalSchur.Upper26Cut15.P248
import ClassicalSchur.Upper26Cut15.P249
import ClassicalSchur.Upper26Cut15.P250
import ClassicalSchur.Upper26Cut15.P251
import ClassicalSchur.Upper26Cut15.P252
import ClassicalSchur.Upper26Cut15.P253
import ClassicalSchur.Upper26Cut15.P254

namespace Upper26CutShard.G15
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P240.low, Upper26CutShard.P240.high),
    (Upper26CutShard.P241.low, Upper26CutShard.P241.high),
    (Upper26CutShard.P242.low, Upper26CutShard.P242.high),
    (Upper26CutShard.P243.low, Upper26CutShard.P243.high),
    (Upper26CutShard.P244.low, Upper26CutShard.P244.high),
    (Upper26CutShard.P245.low, Upper26CutShard.P245.high),
    (Upper26CutShard.P246.low, Upper26CutShard.P246.high),
    (Upper26CutShard.P247.low, Upper26CutShard.P247.high),
    (Upper26CutShard.P248.low, Upper26CutShard.P248.high),
    (Upper26CutShard.P249.low, Upper26CutShard.P249.high),
    (Upper26CutShard.P250.low, Upper26CutShard.P250.high),
    (Upper26CutShard.P251.low, Upper26CutShard.P251.high),
    (Upper26CutShard.P252.low, Upper26CutShard.P252.high),
    (Upper26CutShard.P253.low, Upper26CutShard.P253.high),
    (Upper26CutShard.P254.low, Upper26CutShard.P254.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 690912
  | some (.inl i) => (#[-15, -25, -30, -47, -66, -79, -92, -109, -133, -153] : Array ℤ)[i.val]!
  | some (.inr i) => (#[210, 180, 150, 120, 92, 74, 71, 58, 39, 24, 13, 5, 0, -15, -30] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P240.coefficient,
    Upper26CutShard.P241.coefficient,
    Upper26CutShard.P242.coefficient,
    Upper26CutShard.P243.coefficient,
    Upper26CutShard.P244.coefficient,
    Upper26CutShard.P245.coefficient,
    Upper26CutShard.P246.coefficient,
    Upper26CutShard.P247.coefficient,
    Upper26CutShard.P248.coefficient,
    Upper26CutShard.P249.coefficient,
    Upper26CutShard.P250.coefficient,
    Upper26CutShard.P251.coefficient,
    Upper26CutShard.P252.coefficient,
    Upper26CutShard.P253.coefficient,
    Upper26CutShard.P254.coefficient]
  decide +kernel

end Upper26CutShard.G15
