/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P008
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 31, 34, 37, 66, 95, 125, 154, 156, 186] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[21, 24, 55, 58, 87, 117, 146, 174, 177, 206, 209, 234, 260, 268, 271] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 42012
  | some (.inl i) => (#[-2, 0, -2, -3, -4, -4, -4, -2, -4, -3] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 9, 7, 7, 6, 5, 3, 2, 1, 1, 1, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P008
