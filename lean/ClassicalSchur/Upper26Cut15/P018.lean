/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P018
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 16, 19, 46, 85, 100, 115, 130, 132, 147] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[17, 20, 35, 63, 103, 118, 132, 147, 149, 164, 219, 233, 246, 268, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 43404
  | some (.inl i) => (#[-2, -2, -4, -3, -4, -4, -5, -6, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 5, 3, 2, 1, 1, 1, 1, -1] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P018
