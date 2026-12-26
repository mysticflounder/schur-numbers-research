/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P010
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 26, 29, 31, 56, 80, 105, 129, 131, 155] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[21, 24, 49, 52, 76, 101, 125, 148, 151, 175, 214, 236, 257, 268, 271] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 45531
  | some (.inl i) => (#[-2, -1, -2, -3, -5, -6, -6, -7, -9, -8] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 5, 4, 2, 1, 1, 1, 1, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P010
