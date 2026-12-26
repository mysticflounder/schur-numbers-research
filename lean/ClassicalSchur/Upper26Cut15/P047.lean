/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P047
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[16, 23, 44, 81, 98, 105, 112, 119, 120, 126] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 32, 39, 96, 113, 120, 127, 134, 136, 143, 166, 198, 237, 265, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 46563
  | some (.inl i) => (#[-1, -2, -3, -3, -5, -6, -6, -7, -9, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 5, 4, 2, 1, 1, -1, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P047
