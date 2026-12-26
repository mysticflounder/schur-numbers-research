/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P101
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[17, 21, 33, 97, 106, 110, 115, 119, 120, 123] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 32, 36, 112, 120, 124, 129, 133, 135, 140, 151, 227, 246, 267, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44619
  | some (.inl i) => (#[0, -2, -2, -3, -4, -5, -5, -7, -8, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 6, 6, 4, 3, 2, 1, 2, 0, 0, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P101
