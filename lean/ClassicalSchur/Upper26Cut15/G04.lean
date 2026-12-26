/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P064
import ClassicalSchur.Upper26Cut15.P065
import ClassicalSchur.Upper26Cut15.P066
import ClassicalSchur.Upper26Cut15.P067
import ClassicalSchur.Upper26Cut15.P068
import ClassicalSchur.Upper26Cut15.P069
import ClassicalSchur.Upper26Cut15.P070
import ClassicalSchur.Upper26Cut15.P071
import ClassicalSchur.Upper26Cut15.P072
import ClassicalSchur.Upper26Cut15.P073
import ClassicalSchur.Upper26Cut15.P074
import ClassicalSchur.Upper26Cut15.P075
import ClassicalSchur.Upper26Cut15.P076
import ClassicalSchur.Upper26Cut15.P077
import ClassicalSchur.Upper26Cut15.P078
import ClassicalSchur.Upper26Cut15.P079

namespace Upper26CutShard.G04
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P064.low, Upper26CutShard.P064.high),
    (Upper26CutShard.P065.low, Upper26CutShard.P065.high),
    (Upper26CutShard.P066.low, Upper26CutShard.P066.high),
    (Upper26CutShard.P067.low, Upper26CutShard.P067.high),
    (Upper26CutShard.P068.low, Upper26CutShard.P068.high),
    (Upper26CutShard.P069.low, Upper26CutShard.P069.high),
    (Upper26CutShard.P070.low, Upper26CutShard.P070.high),
    (Upper26CutShard.P071.low, Upper26CutShard.P071.high),
    (Upper26CutShard.P072.low, Upper26CutShard.P072.high),
    (Upper26CutShard.P073.low, Upper26CutShard.P073.high),
    (Upper26CutShard.P074.low, Upper26CutShard.P074.high),
    (Upper26CutShard.P075.low, Upper26CutShard.P075.high),
    (Upper26CutShard.P076.low, Upper26CutShard.P076.high),
    (Upper26CutShard.P077.low, Upper26CutShard.P077.high),
    (Upper26CutShard.P078.low, Upper26CutShard.P078.high),
    (Upper26CutShard.P079.low, Upper26CutShard.P079.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 740877
  | some (.inl i) => (#[-7, -9, -32, -53, -70, -88, -100, -116, -143, -161] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 104, 85, 74, 61, 36, 18, 11, 14, 0, -25, -41] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P064.coefficient,
    Upper26CutShard.P065.coefficient,
    Upper26CutShard.P066.coefficient,
    Upper26CutShard.P067.coefficient,
    Upper26CutShard.P068.coefficient,
    Upper26CutShard.P069.coefficient,
    Upper26CutShard.P070.coefficient,
    Upper26CutShard.P071.coefficient,
    Upper26CutShard.P072.coefficient,
    Upper26CutShard.P073.coefficient,
    Upper26CutShard.P074.coefficient,
    Upper26CutShard.P075.coefficient,
    Upper26CutShard.P076.coefficient,
    Upper26CutShard.P077.coefficient,
    Upper26CutShard.P078.coefficient,
    Upper26CutShard.P079.coefficient]
  decide +kernel

end Upper26CutShard.G04
