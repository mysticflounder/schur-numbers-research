/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P120
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[14, 19, 28, 94, 102, 106, 110, 114, 115, 118] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 30, 34, 109, 117, 120, 124, 128, 130, 134, 145, 222, 247, 268, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 48264
  | some (.inl i) => (#[-1, -3, -3, -4, -5, -7, -8, -9, -11, -12] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 2, 1, 1, 0, 0, 0, 0, 0, -1] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P120
