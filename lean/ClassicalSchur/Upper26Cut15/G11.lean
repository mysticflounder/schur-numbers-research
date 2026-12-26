/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P176
import ClassicalSchur.Upper26Cut15.P177
import ClassicalSchur.Upper26Cut15.P178
import ClassicalSchur.Upper26Cut15.P179
import ClassicalSchur.Upper26Cut15.P180
import ClassicalSchur.Upper26Cut15.P181
import ClassicalSchur.Upper26Cut15.P182
import ClassicalSchur.Upper26Cut15.P183
import ClassicalSchur.Upper26Cut15.P184
import ClassicalSchur.Upper26Cut15.P185
import ClassicalSchur.Upper26Cut15.P186
import ClassicalSchur.Upper26Cut15.P187
import ClassicalSchur.Upper26Cut15.P188
import ClassicalSchur.Upper26Cut15.P189
import ClassicalSchur.Upper26Cut15.P190
import ClassicalSchur.Upper26Cut15.P191

namespace Upper26CutShard.G11
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P176.low, Upper26CutShard.P176.high),
    (Upper26CutShard.P177.low, Upper26CutShard.P177.high),
    (Upper26CutShard.P178.low, Upper26CutShard.P178.high),
    (Upper26CutShard.P179.low, Upper26CutShard.P179.high),
    (Upper26CutShard.P180.low, Upper26CutShard.P180.high),
    (Upper26CutShard.P181.low, Upper26CutShard.P181.high),
    (Upper26CutShard.P182.low, Upper26CutShard.P182.high),
    (Upper26CutShard.P183.low, Upper26CutShard.P183.high),
    (Upper26CutShard.P184.low, Upper26CutShard.P184.high),
    (Upper26CutShard.P185.low, Upper26CutShard.P185.high),
    (Upper26CutShard.P186.low, Upper26CutShard.P186.high),
    (Upper26CutShard.P187.low, Upper26CutShard.P187.high),
    (Upper26CutShard.P188.low, Upper26CutShard.P188.high),
    (Upper26CutShard.P189.low, Upper26CutShard.P189.high),
    (Upper26CutShard.P190.low, Upper26CutShard.P190.high),
    (Upper26CutShard.P191.low, Upper26CutShard.P191.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 738933
  | some (.inl i) => (#[-16, -27, -35, -50, -73, -85, -98, -118, -141, -162] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 96, 81, 76, 62, 41, 23, 14, 1, 0, -12, -37] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P176.coefficient,
    Upper26CutShard.P177.coefficient,
    Upper26CutShard.P178.coefficient,
    Upper26CutShard.P179.coefficient,
    Upper26CutShard.P180.coefficient,
    Upper26CutShard.P181.coefficient,
    Upper26CutShard.P182.coefficient,
    Upper26CutShard.P183.coefficient,
    Upper26CutShard.P184.coefficient,
    Upper26CutShard.P185.coefficient,
    Upper26CutShard.P186.coefficient,
    Upper26CutShard.P187.coefficient,
    Upper26CutShard.P188.coefficient,
    Upper26CutShard.P189.coefficient,
    Upper26CutShard.P190.coefficient,
    Upper26CutShard.P191.coefficient]
  decide +kernel

end Upper26CutShard.G11
