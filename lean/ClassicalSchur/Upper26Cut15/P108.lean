/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P108
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[16, 20, 31, 95, 104, 108, 112, 116, 117, 121] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 31, 35, 110, 118, 122, 127, 131, 133, 137, 148, 219, 247, 268, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 47049
  | some (.inl i) => (#[-1, -3, -2, -4, -5, -6, -7, -8, -9, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 4, 3, 2, 1, 0, 0, 0, 0, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P108
