/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P185
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[10, 27, 34, 100, 106, 110, 113, 116, 117, 119] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 24, 42, 115, 120, 123, 127, 130, 132, 135, 143, 213, 249, 269, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 47292
  | some (.inl i) => (#[-1, -2, -2, -4, -5, -6, -7, -8, -9, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 4, 3, 2, 1, 0, 0, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P185
