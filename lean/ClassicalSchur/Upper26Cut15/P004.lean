/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P004
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[3, 54, 58, 62, 66, 69, 73, 76, 79, 131] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[32, 36, 89, 93, 96, 100, 103, 107, 111, 161, 165, 209, 253, 267, 270] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 51180
  | some (.inl i) => (#[-2, 0, -2, -4, -6, -8, -10, -12, -13, -14] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 2, 0, -2, -3, -4, 1, 1, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P004
