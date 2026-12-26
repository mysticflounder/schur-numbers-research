/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P007
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 35, 38, 41, 73, 106, 139, 142, 144, 177] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[23, 26, 60, 63, 96, 129, 161, 164, 167, 199, 202, 231, 259, 268, 271] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 42921
  | some (.inl i) => (#[-2, 0, -2, -4, -4, -3, -3, -5, -7, -4] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 8, 7, 5, 3, 2, 0, 1, 1, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P007
