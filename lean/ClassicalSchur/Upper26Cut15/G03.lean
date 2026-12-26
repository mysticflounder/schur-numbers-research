/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P048
import ClassicalSchur.Upper26Cut15.P049
import ClassicalSchur.Upper26Cut15.P050
import ClassicalSchur.Upper26Cut15.P051
import ClassicalSchur.Upper26Cut15.P052
import ClassicalSchur.Upper26Cut15.P053
import ClassicalSchur.Upper26Cut15.P054
import ClassicalSchur.Upper26Cut15.P055
import ClassicalSchur.Upper26Cut15.P056
import ClassicalSchur.Upper26Cut15.P057
import ClassicalSchur.Upper26Cut15.P058
import ClassicalSchur.Upper26Cut15.P059
import ClassicalSchur.Upper26Cut15.P060
import ClassicalSchur.Upper26Cut15.P061
import ClassicalSchur.Upper26Cut15.P062
import ClassicalSchur.Upper26Cut15.P063

namespace Upper26CutShard.G03
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P048.low, Upper26CutShard.P048.high),
    (Upper26CutShard.P049.low, Upper26CutShard.P049.high),
    (Upper26CutShard.P050.low, Upper26CutShard.P050.high),
    (Upper26CutShard.P051.low, Upper26CutShard.P051.high),
    (Upper26CutShard.P052.low, Upper26CutShard.P052.high),
    (Upper26CutShard.P053.low, Upper26CutShard.P053.high),
    (Upper26CutShard.P054.low, Upper26CutShard.P054.high),
    (Upper26CutShard.P055.low, Upper26CutShard.P055.high),
    (Upper26CutShard.P056.low, Upper26CutShard.P056.high),
    (Upper26CutShard.P057.low, Upper26CutShard.P057.high),
    (Upper26CutShard.P058.low, Upper26CutShard.P058.high),
    (Upper26CutShard.P059.low, Upper26CutShard.P059.high),
    (Upper26CutShard.P060.low, Upper26CutShard.P060.high),
    (Upper26CutShard.P061.low, Upper26CutShard.P061.high),
    (Upper26CutShard.P062.low, Upper26CutShard.P062.high),
    (Upper26CutShard.P063.low, Upper26CutShard.P063.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 741120
  | some (.inl i) => (#[-8, -29, -38, -53, -70, -85, -99, -112, -141, -159] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 104, 87, 76, 64, 38, 21, 11, -6, 0, -19, -40] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P048.coefficient,
    Upper26CutShard.P049.coefficient,
    Upper26CutShard.P050.coefficient,
    Upper26CutShard.P051.coefficient,
    Upper26CutShard.P052.coefficient,
    Upper26CutShard.P053.coefficient,
    Upper26CutShard.P054.coefficient,
    Upper26CutShard.P055.coefficient,
    Upper26CutShard.P056.coefficient,
    Upper26CutShard.P057.coefficient,
    Upper26CutShard.P058.coefficient,
    Upper26CutShard.P059.coefficient,
    Upper26CutShard.P060.coefficient,
    Upper26CutShard.P061.coefficient,
    Upper26CutShard.P062.coefficient,
    Upper26CutShard.P063.coefficient]
  decide +kernel

end Upper26CutShard.G03
