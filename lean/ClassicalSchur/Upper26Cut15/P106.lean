/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P106
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[16, 21, 31, 93, 101, 106, 110, 114, 115, 118] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 31, 36, 107, 116, 120, 124, 128, 130, 135, 146, 218, 246, 268, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 48507
  | some (.inl i) => (#[-1, -3, -2, -4, -5, -7, -8, -9, -11, -12] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 2, 1, 1, 0, 0, 0, 0, 0, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P106
