/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P224
import ClassicalSchur.Upper26Cut15.P225
import ClassicalSchur.Upper26Cut15.P226
import ClassicalSchur.Upper26Cut15.P227
import ClassicalSchur.Upper26Cut15.P228
import ClassicalSchur.Upper26Cut15.P229
import ClassicalSchur.Upper26Cut15.P230
import ClassicalSchur.Upper26Cut15.P231
import ClassicalSchur.Upper26Cut15.P232
import ClassicalSchur.Upper26Cut15.P233
import ClassicalSchur.Upper26Cut15.P234
import ClassicalSchur.Upper26Cut15.P235
import ClassicalSchur.Upper26Cut15.P236
import ClassicalSchur.Upper26Cut15.P237
import ClassicalSchur.Upper26Cut15.P238
import ClassicalSchur.Upper26Cut15.P239

namespace Upper26CutShard.G14
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P224.low, Upper26CutShard.P224.high),
    (Upper26CutShard.P225.low, Upper26CutShard.P225.high),
    (Upper26CutShard.P226.low, Upper26CutShard.P226.high),
    (Upper26CutShard.P227.low, Upper26CutShard.P227.high),
    (Upper26CutShard.P228.low, Upper26CutShard.P228.high),
    (Upper26CutShard.P229.low, Upper26CutShard.P229.high),
    (Upper26CutShard.P230.low, Upper26CutShard.P230.high),
    (Upper26CutShard.P231.low, Upper26CutShard.P231.high),
    (Upper26CutShard.P232.low, Upper26CutShard.P232.high),
    (Upper26CutShard.P233.low, Upper26CutShard.P233.high),
    (Upper26CutShard.P234.low, Upper26CutShard.P234.high),
    (Upper26CutShard.P235.low, Upper26CutShard.P235.high),
    (Upper26CutShard.P236.low, Upper26CutShard.P236.high),
    (Upper26CutShard.P237.low, Upper26CutShard.P237.high),
    (Upper26CutShard.P238.low, Upper26CutShard.P238.high),
    (Upper26CutShard.P239.low, Upper26CutShard.P239.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 739662
  | some (.inl i) => (#[-16, -3, -32, -52, -70, -85, -99, -119, -143, -165] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 98, 75, 73, 62, 41, 26, 12, 16, 0, -16, -45] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P224.coefficient,
    Upper26CutShard.P225.coefficient,
    Upper26CutShard.P226.coefficient,
    Upper26CutShard.P227.coefficient,
    Upper26CutShard.P228.coefficient,
    Upper26CutShard.P229.coefficient,
    Upper26CutShard.P230.coefficient,
    Upper26CutShard.P231.coefficient,
    Upper26CutShard.P232.coefficient,
    Upper26CutShard.P233.coefficient,
    Upper26CutShard.P234.coefficient,
    Upper26CutShard.P235.coefficient,
    Upper26CutShard.P236.coefficient,
    Upper26CutShard.P237.coefficient,
    Upper26CutShard.P238.coefficient,
    Upper26CutShard.P239.coefficient]
  decide +kernel

end Upper26CutShard.G14
