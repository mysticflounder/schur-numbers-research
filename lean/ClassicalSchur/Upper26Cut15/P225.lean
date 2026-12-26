/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P225
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[9, 30, 36, 104, 109, 112, 115, 118, 119, 121] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 23, 45, 118, 123, 125, 129, 132, 134, 137, 143, 220, 250, 269, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44862
  | some (.inl i) => (#[-1, 0, -2, -3, -4, -4, -5, -7, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 6, 6, 5, 3, 2, 1, 1, 0, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P225
