/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P141
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[12, 29, 38, 100, 107, 110, 114, 117, 118, 121] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 27, 44, 114, 121, 124, 128, 132, 134, 137, 147, 225, 248, 268, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 45834
  | some (.inl i) => (#[-1, 0, -2, -3, -4, -5, -6, -7, -9, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 5, 4, 3, 2, 1, 1, 0, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P141
