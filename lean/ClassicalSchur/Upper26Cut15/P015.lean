/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P015
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 19, 21, 24, 70, 88, 105, 123, 125, 142] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[19, 21, 39, 42, 89, 106, 123, 140, 143, 160, 225, 241, 256, 269, 271] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44133
  | some (.inl i) => (#[-2, -1, -3, -5, -5, -6, -6, -7, -9, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 5, 4, 2, 1, 3, 1, 1, 2, 0] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P015
