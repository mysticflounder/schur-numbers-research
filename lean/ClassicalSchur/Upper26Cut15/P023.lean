/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P023
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[21, 33, 35, 57, 89, 101, 113, 125, 127, 139] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[16, 39, 51, 74, 106, 118, 130, 142, 144, 156, 200, 211, 222, 265, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 45591
  | some (.inl i) => (#[-2, 0, -2, -3, -4, -5, -6, -7, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 6, 5, 4, 3, 2, 1, 1, -1, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P023
