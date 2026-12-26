/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P096
import ClassicalSchur.Upper26Cut15.P097
import ClassicalSchur.Upper26Cut15.P098
import ClassicalSchur.Upper26Cut15.P099
import ClassicalSchur.Upper26Cut15.P100
import ClassicalSchur.Upper26Cut15.P101
import ClassicalSchur.Upper26Cut15.P102
import ClassicalSchur.Upper26Cut15.P103
import ClassicalSchur.Upper26Cut15.P104
import ClassicalSchur.Upper26Cut15.P105
import ClassicalSchur.Upper26Cut15.P106
import ClassicalSchur.Upper26Cut15.P107
import ClassicalSchur.Upper26Cut15.P108
import ClassicalSchur.Upper26Cut15.P109
import ClassicalSchur.Upper26Cut15.P110
import ClassicalSchur.Upper26Cut15.P111

namespace Upper26CutShard.G06
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P096.low, Upper26CutShard.P096.high),
    (Upper26CutShard.P097.low, Upper26CutShard.P097.high),
    (Upper26CutShard.P098.low, Upper26CutShard.P098.high),
    (Upper26CutShard.P099.low, Upper26CutShard.P099.high),
    (Upper26CutShard.P100.low, Upper26CutShard.P100.high),
    (Upper26CutShard.P101.low, Upper26CutShard.P101.high),
    (Upper26CutShard.P102.low, Upper26CutShard.P102.high),
    (Upper26CutShard.P103.low, Upper26CutShard.P103.high),
    (Upper26CutShard.P104.low, Upper26CutShard.P104.high),
    (Upper26CutShard.P105.low, Upper26CutShard.P105.high),
    (Upper26CutShard.P106.low, Upper26CutShard.P106.high),
    (Upper26CutShard.P107.low, Upper26CutShard.P107.high),
    (Upper26CutShard.P108.low, Upper26CutShard.P108.high),
    (Upper26CutShard.P109.low, Upper26CutShard.P109.high),
    (Upper26CutShard.P110.low, Upper26CutShard.P110.high),
    (Upper26CutShard.P111.low, Upper26CutShard.P111.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 732129
  | some (.inl i) => (#[-15, -40, -32, -53, -70, -87, -98, -113, -142, -161] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 102, 86, 76, 62, 38, 21, 11, 9, 0, 0, -32] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P096.coefficient,
    Upper26CutShard.P097.coefficient,
    Upper26CutShard.P098.coefficient,
    Upper26CutShard.P099.coefficient,
    Upper26CutShard.P100.coefficient,
    Upper26CutShard.P101.coefficient,
    Upper26CutShard.P102.coefficient,
    Upper26CutShard.P103.coefficient,
    Upper26CutShard.P104.coefficient,
    Upper26CutShard.P105.coefficient,
    Upper26CutShard.P106.coefficient,
    Upper26CutShard.P107.coefficient,
    Upper26CutShard.P108.coefficient,
    Upper26CutShard.P109.coefficient,
    Upper26CutShard.P110.coefficient,
    Upper26CutShard.P111.coefficient]
  decide +kernel

end Upper26CutShard.G06
