/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P022
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[11, 24, 26, 49, 82, 95, 108, 120, 122, 134] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[17, 30, 43, 66, 99, 112, 124, 137, 139, 151, 198, 209, 220, 265, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 46563
  | some (.inl i) => (#[-2, -2, -4, -3, -5, -6, -6, -7, -9, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 5, 4, 2, 1, 1, -1, -1, -1, -1] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P022
