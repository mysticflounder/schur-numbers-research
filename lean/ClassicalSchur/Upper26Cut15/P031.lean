/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P031
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[23, 33, 50, 66, 91, 100, 110, 119, 121, 130] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[15, 40, 50, 82, 107, 116, 126, 135, 138, 147, 181, 221, 229, 262, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 46320
  | some (.inl i) => (#[1, 0, -2, -3, -5, -6, -6, -7, -9, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 5, 4, 2, 1, 1, 2, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P031
