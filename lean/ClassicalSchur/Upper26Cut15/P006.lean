/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P006
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 39, 42, 45, 48, 86, 123, 126, 129, 166] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[25, 28, 67, 70, 73, 110, 147, 150, 154, 190, 193, 225, 258, 268, 271] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 46017
  | some (.inl i) => (#[-2, 0, -2, -4, -6, -6, -5, -7, -9, -8] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 6, 4, 2, 1, -1, 1, 1, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P006
