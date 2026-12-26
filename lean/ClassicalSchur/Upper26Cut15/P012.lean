/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P012
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 23, 25, 28, 48, 69, 90, 111, 113, 134] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[20, 23, 45, 47, 68, 89, 110, 130, 133, 154, 218, 237, 255, 269, 271] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 47049
  | some (.inl i) => (#[-2, -2, -4, -3, -5, -7, -8, -9, -11, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 3, 1, 1, 0, 1, 1, 1, 1, -1] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P012
