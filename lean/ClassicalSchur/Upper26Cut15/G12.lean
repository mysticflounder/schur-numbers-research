/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P192
import ClassicalSchur.Upper26Cut15.P193
import ClassicalSchur.Upper26Cut15.P194
import ClassicalSchur.Upper26Cut15.P195
import ClassicalSchur.Upper26Cut15.P196
import ClassicalSchur.Upper26Cut15.P197
import ClassicalSchur.Upper26Cut15.P198
import ClassicalSchur.Upper26Cut15.P199
import ClassicalSchur.Upper26Cut15.P200
import ClassicalSchur.Upper26Cut15.P201
import ClassicalSchur.Upper26Cut15.P202
import ClassicalSchur.Upper26Cut15.P203
import ClassicalSchur.Upper26Cut15.P204
import ClassicalSchur.Upper26Cut15.P205
import ClassicalSchur.Upper26Cut15.P206
import ClassicalSchur.Upper26Cut15.P207

namespace Upper26CutShard.G12
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P192.low, Upper26CutShard.P192.high),
    (Upper26CutShard.P193.low, Upper26CutShard.P193.high),
    (Upper26CutShard.P194.low, Upper26CutShard.P194.high),
    (Upper26CutShard.P195.low, Upper26CutShard.P195.high),
    (Upper26CutShard.P196.low, Upper26CutShard.P196.high),
    (Upper26CutShard.P197.low, Upper26CutShard.P197.high),
    (Upper26CutShard.P198.low, Upper26CutShard.P198.high),
    (Upper26CutShard.P199.low, Upper26CutShard.P199.high),
    (Upper26CutShard.P200.low, Upper26CutShard.P200.high),
    (Upper26CutShard.P201.low, Upper26CutShard.P201.high),
    (Upper26CutShard.P202.low, Upper26CutShard.P202.high),
    (Upper26CutShard.P203.low, Upper26CutShard.P203.high),
    (Upper26CutShard.P204.low, Upper26CutShard.P204.high),
    (Upper26CutShard.P205.low, Upper26CutShard.P205.high),
    (Upper26CutShard.P206.low, Upper26CutShard.P206.high),
    (Upper26CutShard.P207.low, Upper26CutShard.P207.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 741849
  | some (.inl i) => (#[-16, -1, -32, -53, -73, -86, -101, -117, -144, -164] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 98, 78, 73, 60, 39, 23, 11, 15, 0, -16, -48] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P192.coefficient,
    Upper26CutShard.P193.coefficient,
    Upper26CutShard.P194.coefficient,
    Upper26CutShard.P195.coefficient,
    Upper26CutShard.P196.coefficient,
    Upper26CutShard.P197.coefficient,
    Upper26CutShard.P198.coefficient,
    Upper26CutShard.P199.coefficient,
    Upper26CutShard.P200.coefficient,
    Upper26CutShard.P201.coefficient,
    Upper26CutShard.P202.coefficient,
    Upper26CutShard.P203.coefficient,
    Upper26CutShard.P204.coefficient,
    Upper26CutShard.P205.coefficient,
    Upper26CutShard.P206.coefficient,
    Upper26CutShard.P207.coefficient]
  decide +kernel

end Upper26CutShard.G12
