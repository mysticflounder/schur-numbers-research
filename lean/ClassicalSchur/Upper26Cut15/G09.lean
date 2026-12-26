/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P144
import ClassicalSchur.Upper26Cut15.P145
import ClassicalSchur.Upper26Cut15.P146
import ClassicalSchur.Upper26Cut15.P147
import ClassicalSchur.Upper26Cut15.P148
import ClassicalSchur.Upper26Cut15.P149
import ClassicalSchur.Upper26Cut15.P150
import ClassicalSchur.Upper26Cut15.P151
import ClassicalSchur.Upper26Cut15.P152
import ClassicalSchur.Upper26Cut15.P153
import ClassicalSchur.Upper26Cut15.P154
import ClassicalSchur.Upper26Cut15.P155
import ClassicalSchur.Upper26Cut15.P156
import ClassicalSchur.Upper26Cut15.P157
import ClassicalSchur.Upper26Cut15.P158
import ClassicalSchur.Upper26Cut15.P159

namespace Upper26CutShard.G09
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P144.low, Upper26CutShard.P144.high),
    (Upper26CutShard.P145.low, Upper26CutShard.P145.high),
    (Upper26CutShard.P146.low, Upper26CutShard.P146.high),
    (Upper26CutShard.P147.low, Upper26CutShard.P147.high),
    (Upper26CutShard.P148.low, Upper26CutShard.P148.high),
    (Upper26CutShard.P149.low, Upper26CutShard.P149.high),
    (Upper26CutShard.P150.low, Upper26CutShard.P150.high),
    (Upper26CutShard.P151.low, Upper26CutShard.P151.high),
    (Upper26CutShard.P152.low, Upper26CutShard.P152.high),
    (Upper26CutShard.P153.low, Upper26CutShard.P153.high),
    (Upper26CutShard.P154.low, Upper26CutShard.P154.high),
    (Upper26CutShard.P155.low, Upper26CutShard.P155.high),
    (Upper26CutShard.P156.low, Upper26CutShard.P156.high),
    (Upper26CutShard.P157.low, Upper26CutShard.P157.high),
    (Upper26CutShard.P158.low, Upper26CutShard.P158.high),
    (Upper26CutShard.P159.low, Upper26CutShard.P159.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 738447
  | some (.inl i) => (#[-16, -19, -32, -51, -72, -90, -98, -117, -142, -164] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 97, 79, 74, 62, 37, 24, 13, 11, 0, -16, -34] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P144.coefficient,
    Upper26CutShard.P145.coefficient,
    Upper26CutShard.P146.coefficient,
    Upper26CutShard.P147.coefficient,
    Upper26CutShard.P148.coefficient,
    Upper26CutShard.P149.coefficient,
    Upper26CutShard.P150.coefficient,
    Upper26CutShard.P151.coefficient,
    Upper26CutShard.P152.coefficient,
    Upper26CutShard.P153.coefficient,
    Upper26CutShard.P154.coefficient,
    Upper26CutShard.P155.coefficient,
    Upper26CutShard.P156.coefficient,
    Upper26CutShard.P157.coefficient,
    Upper26CutShard.P158.coefficient,
    Upper26CutShard.P159.coefficient]
  decide +kernel

end Upper26CutShard.G09
