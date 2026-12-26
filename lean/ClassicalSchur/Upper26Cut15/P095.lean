/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P095
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[18, 23, 34, 93, 102, 107, 111, 115, 117, 120] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 33, 38, 107, 117, 121, 125, 130, 132, 137, 149, 225, 245, 267, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 47292
  | some (.inl i) => (#[-1, -2, -2, -4, -5, -6, -8, -8, -10, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 3, 3, 1, 1, 0, 1, 0, 0, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P095
