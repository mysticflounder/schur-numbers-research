/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P024
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[29, 41, 43, 64, 95, 107, 118, 130, 132, 143] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[16, 47, 59, 81, 111, 123, 135, 146, 149, 160, 203, 213, 224, 265, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44376
  | some (.inl i) => (#[1, 1, -1, -3, -3, -4, -5, -6, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 5, 4, 2, 3, 1, 0, -2, -4] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P024
