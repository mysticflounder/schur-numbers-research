/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P016
import ClassicalSchur.Upper26Cut15.P017
import ClassicalSchur.Upper26Cut15.P018
import ClassicalSchur.Upper26Cut15.P019
import ClassicalSchur.Upper26Cut15.P020
import ClassicalSchur.Upper26Cut15.P021
import ClassicalSchur.Upper26Cut15.P022
import ClassicalSchur.Upper26Cut15.P023
import ClassicalSchur.Upper26Cut15.P024
import ClassicalSchur.Upper26Cut15.P025
import ClassicalSchur.Upper26Cut15.P026
import ClassicalSchur.Upper26Cut15.P027
import ClassicalSchur.Upper26Cut15.P028
import ClassicalSchur.Upper26Cut15.P029
import ClassicalSchur.Upper26Cut15.P030
import ClassicalSchur.Upper26Cut15.P031

namespace Upper26CutShard.G01
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P016.low, Upper26CutShard.P016.high),
    (Upper26CutShard.P017.low, Upper26CutShard.P017.high),
    (Upper26CutShard.P018.low, Upper26CutShard.P018.high),
    (Upper26CutShard.P019.low, Upper26CutShard.P019.high),
    (Upper26CutShard.P020.low, Upper26CutShard.P020.high),
    (Upper26CutShard.P021.low, Upper26CutShard.P021.high),
    (Upper26CutShard.P022.low, Upper26CutShard.P022.high),
    (Upper26CutShard.P023.low, Upper26CutShard.P023.high),
    (Upper26CutShard.P024.low, Upper26CutShard.P024.high),
    (Upper26CutShard.P025.low, Upper26CutShard.P025.high),
    (Upper26CutShard.P026.low, Upper26CutShard.P026.high),
    (Upper26CutShard.P027.low, Upper26CutShard.P027.high),
    (Upper26CutShard.P028.low, Upper26CutShard.P028.high),
    (Upper26CutShard.P029.low, Upper26CutShard.P029.high),
    (Upper26CutShard.P030.low, Upper26CutShard.P030.high),
    (Upper26CutShard.P031.low, Upper26CutShard.P031.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 737901
  | some (.inl i) => (#[-12, -16, -48, -53, -72, -90, -102, -114, -144, -159] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 104, 86, 73, 61, 33, 16, 17, 11, -6, -12, -35] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P016.coefficient,
    Upper26CutShard.P017.coefficient,
    Upper26CutShard.P018.coefficient,
    Upper26CutShard.P019.coefficient,
    Upper26CutShard.P020.coefficient,
    Upper26CutShard.P021.coefficient,
    Upper26CutShard.P022.coefficient,
    Upper26CutShard.P023.coefficient,
    Upper26CutShard.P024.coefficient,
    Upper26CutShard.P025.coefficient,
    Upper26CutShard.P026.coefficient,
    Upper26CutShard.P027.coefficient,
    Upper26CutShard.P028.coefficient,
    Upper26CutShard.P029.coefficient,
    Upper26CutShard.P030.coefficient,
    Upper26CutShard.P031.coefficient]
  decide +kernel

end Upper26CutShard.G01
