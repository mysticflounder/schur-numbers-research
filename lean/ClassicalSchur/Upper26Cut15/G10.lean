/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P160
import ClassicalSchur.Upper26Cut15.P161
import ClassicalSchur.Upper26Cut15.P162
import ClassicalSchur.Upper26Cut15.P163
import ClassicalSchur.Upper26Cut15.P164
import ClassicalSchur.Upper26Cut15.P165
import ClassicalSchur.Upper26Cut15.P166
import ClassicalSchur.Upper26Cut15.P167
import ClassicalSchur.Upper26Cut15.P168
import ClassicalSchur.Upper26Cut15.P169
import ClassicalSchur.Upper26Cut15.P170
import ClassicalSchur.Upper26Cut15.P171
import ClassicalSchur.Upper26Cut15.P172
import ClassicalSchur.Upper26Cut15.P173
import ClassicalSchur.Upper26Cut15.P174
import ClassicalSchur.Upper26Cut15.P175

namespace Upper26CutShard.G10
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P160.low, Upper26CutShard.P160.high),
    (Upper26CutShard.P161.low, Upper26CutShard.P161.high),
    (Upper26CutShard.P162.low, Upper26CutShard.P162.high),
    (Upper26CutShard.P163.low, Upper26CutShard.P163.high),
    (Upper26CutShard.P164.low, Upper26CutShard.P164.high),
    (Upper26CutShard.P165.low, Upper26CutShard.P165.high),
    (Upper26CutShard.P166.low, Upper26CutShard.P166.high),
    (Upper26CutShard.P167.low, Upper26CutShard.P167.high),
    (Upper26CutShard.P168.low, Upper26CutShard.P168.high),
    (Upper26CutShard.P169.low, Upper26CutShard.P169.high),
    (Upper26CutShard.P170.low, Upper26CutShard.P170.high),
    (Upper26CutShard.P171.low, Upper26CutShard.P171.high),
    (Upper26CutShard.P172.low, Upper26CutShard.P172.high),
    (Upper26CutShard.P173.low, Upper26CutShard.P173.high),
    (Upper26CutShard.P174.low, Upper26CutShard.P174.high),
    (Upper26CutShard.P175.low, Upper26CutShard.P175.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 736989
  | some (.inl i) => (#[-16, -36, -41, -51, -69, -84, -96, -115, -140, -159] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 160, 128, 101, 85, 77, 64, 41, 25, 13, -9, 0, -12, -32] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P160.coefficient,
    Upper26CutShard.P161.coefficient,
    Upper26CutShard.P162.coefficient,
    Upper26CutShard.P163.coefficient,
    Upper26CutShard.P164.coefficient,
    Upper26CutShard.P165.coefficient,
    Upper26CutShard.P166.coefficient,
    Upper26CutShard.P167.coefficient,
    Upper26CutShard.P168.coefficient,
    Upper26CutShard.P169.coefficient,
    Upper26CutShard.P170.coefficient,
    Upper26CutShard.P171.coefficient,
    Upper26CutShard.P172.coefficient,
    Upper26CutShard.P173.coefficient,
    Upper26CutShard.P174.coefficient,
    Upper26CutShard.P175.coefficient]
  decide +kernel

end Upper26CutShard.G10
