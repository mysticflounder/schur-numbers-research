/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P057
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[25, 31, 50, 88, 103, 109, 115, 121, 122, 127] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 41, 47, 103, 117, 123, 130, 136, 138, 144, 164, 207, 241, 266, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 45105
  | some (.inl i) => (#[0, -1, -2, -3, -4, -4, -5, -6, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 5, 3, 2, 1, 0, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P057
