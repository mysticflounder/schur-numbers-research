/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P128
import ClassicalSchur.Upper26Cut15.P129
import ClassicalSchur.Upper26Cut15.P130
import ClassicalSchur.Upper26Cut15.P131
import ClassicalSchur.Upper26Cut15.P132
import ClassicalSchur.Upper26Cut15.P133
import ClassicalSchur.Upper26Cut15.P134
import ClassicalSchur.Upper26Cut15.P135
import ClassicalSchur.Upper26Cut15.P136
import ClassicalSchur.Upper26Cut15.P137
import ClassicalSchur.Upper26Cut15.P138
import ClassicalSchur.Upper26Cut15.P139
import ClassicalSchur.Upper26Cut15.P140
import ClassicalSchur.Upper26Cut15.P141
import ClassicalSchur.Upper26Cut15.P142
import ClassicalSchur.Upper26Cut15.P143

namespace Upper26CutShard.G08
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P128.low, Upper26CutShard.P128.high),
    (Upper26CutShard.P129.low, Upper26CutShard.P129.high),
    (Upper26CutShard.P130.low, Upper26CutShard.P130.high),
    (Upper26CutShard.P131.low, Upper26CutShard.P131.high),
    (Upper26CutShard.P132.low, Upper26CutShard.P132.high),
    (Upper26CutShard.P133.low, Upper26CutShard.P133.high),
    (Upper26CutShard.P134.low, Upper26CutShard.P134.high),
    (Upper26CutShard.P135.low, Upper26CutShard.P135.high),
    (Upper26CutShard.P136.low, Upper26CutShard.P136.high),
    (Upper26CutShard.P137.low, Upper26CutShard.P137.high),
    (Upper26CutShard.P138.low, Upper26CutShard.P138.high),
    (Upper26CutShard.P139.low, Upper26CutShard.P139.high),
    (Upper26CutShard.P140.low, Upper26CutShard.P140.high),
    (Upper26CutShard.P141.low, Upper26CutShard.P141.high),
    (Upper26CutShard.P142.low, Upper26CutShard.P142.high),
    (Upper26CutShard.P143.low, Upper26CutShard.P143.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 742578
  | some (.inl i) => (#[-16, -4, -32, -52, -76, -90, -99, -119, -144, -166] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 97, 75, 73, 60, 38, 19, 12, 16, 0, -16, -44] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P128.coefficient,
    Upper26CutShard.P129.coefficient,
    Upper26CutShard.P130.coefficient,
    Upper26CutShard.P131.coefficient,
    Upper26CutShard.P132.coefficient,
    Upper26CutShard.P133.coefficient,
    Upper26CutShard.P134.coefficient,
    Upper26CutShard.P135.coefficient,
    Upper26CutShard.P136.coefficient,
    Upper26CutShard.P137.coefficient,
    Upper26CutShard.P138.coefficient,
    Upper26CutShard.P139.coefficient,
    Upper26CutShard.P140.coefficient,
    Upper26CutShard.P141.coefficient,
    Upper26CutShard.P142.coefficient,
    Upper26CutShard.P143.coefficient]
  decide +kernel

end Upper26CutShard.G08
