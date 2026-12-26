/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P237
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[9, 28, 34, 102, 107, 110, 113, 115, 116, 118] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 23, 43, 116, 121, 123, 126, 129, 131, 134, 141, 217, 250, 269, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 47292
  | some (.inl i) => (#[-1, -1, -2, -4, -5, -6, -7, -8, -10, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 3, 3, 2, 1, 0, 1, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P237
