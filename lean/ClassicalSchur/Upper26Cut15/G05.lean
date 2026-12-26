/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P080
import ClassicalSchur.Upper26Cut15.P081
import ClassicalSchur.Upper26Cut15.P082
import ClassicalSchur.Upper26Cut15.P083
import ClassicalSchur.Upper26Cut15.P084
import ClassicalSchur.Upper26Cut15.P085
import ClassicalSchur.Upper26Cut15.P086
import ClassicalSchur.Upper26Cut15.P087
import ClassicalSchur.Upper26Cut15.P088
import ClassicalSchur.Upper26Cut15.P089
import ClassicalSchur.Upper26Cut15.P090
import ClassicalSchur.Upper26Cut15.P091
import ClassicalSchur.Upper26Cut15.P092
import ClassicalSchur.Upper26Cut15.P093
import ClassicalSchur.Upper26Cut15.P094
import ClassicalSchur.Upper26Cut15.P095

namespace Upper26CutShard.G05
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P080.low, Upper26CutShard.P080.high),
    (Upper26CutShard.P081.low, Upper26CutShard.P081.high),
    (Upper26CutShard.P082.low, Upper26CutShard.P082.high),
    (Upper26CutShard.P083.low, Upper26CutShard.P083.high),
    (Upper26CutShard.P084.low, Upper26CutShard.P084.high),
    (Upper26CutShard.P085.low, Upper26CutShard.P085.high),
    (Upper26CutShard.P086.low, Upper26CutShard.P086.high),
    (Upper26CutShard.P087.low, Upper26CutShard.P087.high),
    (Upper26CutShard.P088.low, Upper26CutShard.P088.high),
    (Upper26CutShard.P089.low, Upper26CutShard.P089.high),
    (Upper26CutShard.P090.low, Upper26CutShard.P090.high),
    (Upper26CutShard.P091.low, Upper26CutShard.P091.high),
    (Upper26CutShard.P092.low, Upper26CutShard.P092.high),
    (Upper26CutShard.P093.low, Upper26CutShard.P093.high),
    (Upper26CutShard.P094.low, Upper26CutShard.P094.high),
    (Upper26CutShard.P095.low, Upper26CutShard.P095.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 738690
  | some (.inl i) => (#[-16, -21, -32, -54, -73, -90, -103, -117, -146, -164] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 100, 81, 69, 60, 35, 18, 10, 16, 0, -11, -32] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P080.coefficient,
    Upper26CutShard.P081.coefficient,
    Upper26CutShard.P082.coefficient,
    Upper26CutShard.P083.coefficient,
    Upper26CutShard.P084.coefficient,
    Upper26CutShard.P085.coefficient,
    Upper26CutShard.P086.coefficient,
    Upper26CutShard.P087.coefficient,
    Upper26CutShard.P088.coefficient,
    Upper26CutShard.P089.coefficient,
    Upper26CutShard.P090.coefficient,
    Upper26CutShard.P091.coefficient,
    Upper26CutShard.P092.coefficient,
    Upper26CutShard.P093.coefficient,
    Upper26CutShard.P094.coefficient,
    Upper26CutShard.P095.coefficient]
  decide +kernel

end Upper26CutShard.G05
