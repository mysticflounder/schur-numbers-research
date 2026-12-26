/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P208
import ClassicalSchur.Upper26Cut15.P209
import ClassicalSchur.Upper26Cut15.P210
import ClassicalSchur.Upper26Cut15.P211
import ClassicalSchur.Upper26Cut15.P212
import ClassicalSchur.Upper26Cut15.P213
import ClassicalSchur.Upper26Cut15.P214
import ClassicalSchur.Upper26Cut15.P215
import ClassicalSchur.Upper26Cut15.P216
import ClassicalSchur.Upper26Cut15.P217
import ClassicalSchur.Upper26Cut15.P218
import ClassicalSchur.Upper26Cut15.P219
import ClassicalSchur.Upper26Cut15.P220
import ClassicalSchur.Upper26Cut15.P221
import ClassicalSchur.Upper26Cut15.P222
import ClassicalSchur.Upper26Cut15.P223

namespace Upper26CutShard.G13
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P208.low, Upper26CutShard.P208.high),
    (Upper26CutShard.P209.low, Upper26CutShard.P209.high),
    (Upper26CutShard.P210.low, Upper26CutShard.P210.high),
    (Upper26CutShard.P211.low, Upper26CutShard.P211.high),
    (Upper26CutShard.P212.low, Upper26CutShard.P212.high),
    (Upper26CutShard.P213.low, Upper26CutShard.P213.high),
    (Upper26CutShard.P214.low, Upper26CutShard.P214.high),
    (Upper26CutShard.P215.low, Upper26CutShard.P215.high),
    (Upper26CutShard.P216.low, Upper26CutShard.P216.high),
    (Upper26CutShard.P217.low, Upper26CutShard.P217.high),
    (Upper26CutShard.P218.low, Upper26CutShard.P218.high),
    (Upper26CutShard.P219.low, Upper26CutShard.P219.high),
    (Upper26CutShard.P220.low, Upper26CutShard.P220.high),
    (Upper26CutShard.P221.low, Upper26CutShard.P221.high),
    (Upper26CutShard.P222.low, Upper26CutShard.P222.high),
    (Upper26CutShard.P223.low, Upper26CutShard.P223.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 742092
  | some (.inl i) => (#[-16, 0, -32, -51, -72, -86, -103, -120, -143, -165] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 98, 76, 71, 59, 40, 23, 13, 16, 0, -16, -48] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P208.coefficient,
    Upper26CutShard.P209.coefficient,
    Upper26CutShard.P210.coefficient,
    Upper26CutShard.P211.coefficient,
    Upper26CutShard.P212.coefficient,
    Upper26CutShard.P213.coefficient,
    Upper26CutShard.P214.coefficient,
    Upper26CutShard.P215.coefficient,
    Upper26CutShard.P216.coefficient,
    Upper26CutShard.P217.coefficient,
    Upper26CutShard.P218.coefficient,
    Upper26CutShard.P219.coefficient,
    Upper26CutShard.P220.coefficient,
    Upper26CutShard.P221.coefficient,
    Upper26CutShard.P222.coefficient,
    Upper26CutShard.P223.coefficient]
  decide +kernel

end Upper26CutShard.G13
