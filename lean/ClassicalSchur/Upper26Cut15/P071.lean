/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P071
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[24, 29, 44, 92, 104, 109, 115, 120, 121, 125] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 39, 45, 107, 119, 124, 129, 134, 137, 142, 158, 216, 243, 266, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 45105
  | some (.inl i) => (#[0, 0, -2, -3, -4, -5, -5, -6, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 4, 3, 2, 1, 1, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P071
