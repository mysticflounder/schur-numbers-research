/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P009
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 29, 31, 34, 60, 87, 114, 140, 142, 169] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[21, 24, 52, 55, 81, 108, 134, 160, 163, 189, 212, 235, 258, 268, 271] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 43467
  | some (.inl i) => (#[-2, 0, -2, -3, -4, -4, -5, -5, -7, -5] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 5, 3, 2, 1, 1, 1, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P009
