/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P112
import ClassicalSchur.Upper26Cut15.P113
import ClassicalSchur.Upper26Cut15.P114
import ClassicalSchur.Upper26Cut15.P115
import ClassicalSchur.Upper26Cut15.P116
import ClassicalSchur.Upper26Cut15.P117
import ClassicalSchur.Upper26Cut15.P118
import ClassicalSchur.Upper26Cut15.P119
import ClassicalSchur.Upper26Cut15.P120
import ClassicalSchur.Upper26Cut15.P121
import ClassicalSchur.Upper26Cut15.P122
import ClassicalSchur.Upper26Cut15.P123
import ClassicalSchur.Upper26Cut15.P124
import ClassicalSchur.Upper26Cut15.P125
import ClassicalSchur.Upper26Cut15.P126
import ClassicalSchur.Upper26Cut15.P127

namespace Upper26CutShard.G07
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P112.low, Upper26CutShard.P112.high),
    (Upper26CutShard.P113.low, Upper26CutShard.P113.high),
    (Upper26CutShard.P114.low, Upper26CutShard.P114.high),
    (Upper26CutShard.P115.low, Upper26CutShard.P115.high),
    (Upper26CutShard.P116.low, Upper26CutShard.P116.high),
    (Upper26CutShard.P117.low, Upper26CutShard.P117.high),
    (Upper26CutShard.P118.low, Upper26CutShard.P118.high),
    (Upper26CutShard.P119.low, Upper26CutShard.P119.high),
    (Upper26CutShard.P120.low, Upper26CutShard.P120.high),
    (Upper26CutShard.P121.low, Upper26CutShard.P121.high),
    (Upper26CutShard.P122.low, Upper26CutShard.P122.high),
    (Upper26CutShard.P123.low, Upper26CutShard.P123.high),
    (Upper26CutShard.P124.low, Upper26CutShard.P124.high),
    (Upper26CutShard.P125.low, Upper26CutShard.P125.high),
    (Upper26CutShard.P126.low, Upper26CutShard.P126.high),
    (Upper26CutShard.P127.low, Upper26CutShard.P127.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 730185
  | some (.inl i) => (#[-16, -38, -33, -52, -66, -82, -95, -113, -142, -160] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 104, 86, 78, 65, 42, 23, 12, 6, 0, -4, -31] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P112.coefficient,
    Upper26CutShard.P113.coefficient,
    Upper26CutShard.P114.coefficient,
    Upper26CutShard.P115.coefficient,
    Upper26CutShard.P116.coefficient,
    Upper26CutShard.P117.coefficient,
    Upper26CutShard.P118.coefficient,
    Upper26CutShard.P119.coefficient,
    Upper26CutShard.P120.coefficient,
    Upper26CutShard.P121.coefficient,
    Upper26CutShard.P122.coefficient,
    Upper26CutShard.P123.coefficient,
    Upper26CutShard.P124.coefficient,
    Upper26CutShard.P125.coefficient,
    Upper26CutShard.P126.coefficient,
    Upper26CutShard.P127.coefficient]
  decide +kernel

end Upper26CutShard.G07
