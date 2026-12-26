/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P110
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[16, 20, 30, 98, 107, 111, 115, 119, 120, 123] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 31, 35, 113, 121, 125, 129, 133, 135, 139, 150, 220, 247, 268, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44376
  | some (.inl i) => (#[-1, -3, -2, -3, -4, -4, -5, -6, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 5, 3, 2, 1, 0, 0, 0, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P110
