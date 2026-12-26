/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P094
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[18, 23, 35, 91, 101, 105, 110, 114, 115, 119] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 34, 38, 106, 115, 120, 124, 129, 131, 135, 148, 224, 245, 267, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 48021
  | some (.inl i) => (#[-1, -2, -2, -4, -5, -7, -8, -9, -10, -12] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 2, 2, 1, 0, 0, 1, 0, 0, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P094
