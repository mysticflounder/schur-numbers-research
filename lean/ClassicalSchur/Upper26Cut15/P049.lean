/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P049
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[15, 22, 43, 87, 104, 111, 117, 124, 125, 131] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 31, 38, 102, 119, 125, 132, 139, 141, 148, 170, 200, 239, 265, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44376
  | some (.inl i) => (#[-1, -2, -3, -3, -3, -4, -5, -6, -7, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 8, 7, 6, 5, 4, 2, 1, -1, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P049
