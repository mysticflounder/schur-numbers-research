/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P032
import ClassicalSchur.Upper26Cut15.P033
import ClassicalSchur.Upper26Cut15.P034
import ClassicalSchur.Upper26Cut15.P035
import ClassicalSchur.Upper26Cut15.P036
import ClassicalSchur.Upper26Cut15.P037
import ClassicalSchur.Upper26Cut15.P038
import ClassicalSchur.Upper26Cut15.P039
import ClassicalSchur.Upper26Cut15.P040
import ClassicalSchur.Upper26Cut15.P041
import ClassicalSchur.Upper26Cut15.P042
import ClassicalSchur.Upper26Cut15.P043
import ClassicalSchur.Upper26Cut15.P044
import ClassicalSchur.Upper26Cut15.P045
import ClassicalSchur.Upper26Cut15.P046
import ClassicalSchur.Upper26Cut15.P047

namespace Upper26CutShard.G02
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P032.low, Upper26CutShard.P032.high),
    (Upper26CutShard.P033.low, Upper26CutShard.P033.high),
    (Upper26CutShard.P034.low, Upper26CutShard.P034.high),
    (Upper26CutShard.P035.low, Upper26CutShard.P035.high),
    (Upper26CutShard.P036.low, Upper26CutShard.P036.high),
    (Upper26CutShard.P037.low, Upper26CutShard.P037.high),
    (Upper26CutShard.P038.low, Upper26CutShard.P038.high),
    (Upper26CutShard.P039.low, Upper26CutShard.P039.high),
    (Upper26CutShard.P040.low, Upper26CutShard.P040.high),
    (Upper26CutShard.P041.low, Upper26CutShard.P041.high),
    (Upper26CutShard.P042.low, Upper26CutShard.P042.high),
    (Upper26CutShard.P043.low, Upper26CutShard.P043.high),
    (Upper26CutShard.P044.low, Upper26CutShard.P044.high),
    (Upper26CutShard.P045.low, Upper26CutShard.P045.high),
    (Upper26CutShard.P046.low, Upper26CutShard.P046.high),
    (Upper26CutShard.P047.low, Upper26CutShard.P047.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 739905
  | some (.inl i) => (#[-8, -24, -34, -51, -74, -89, -97, -112, -142, -158] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 101, 86, 77, 65, 37, 18, 14, 2, 0, -22, -37] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P032.coefficient,
    Upper26CutShard.P033.coefficient,
    Upper26CutShard.P034.coefficient,
    Upper26CutShard.P035.coefficient,
    Upper26CutShard.P036.coefficient,
    Upper26CutShard.P037.coefficient,
    Upper26CutShard.P038.coefficient,
    Upper26CutShard.P039.coefficient,
    Upper26CutShard.P040.coefficient,
    Upper26CutShard.P041.coefficient,
    Upper26CutShard.P042.coefficient,
    Upper26CutShard.P043.coefficient,
    Upper26CutShard.P044.coefficient,
    Upper26CutShard.P045.coefficient,
    Upper26CutShard.P046.coefficient,
    Upper26CutShard.P047.coefficient]
  decide +kernel

end Upper26CutShard.G02
