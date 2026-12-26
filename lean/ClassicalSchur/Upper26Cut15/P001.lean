/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P001
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[6, 13, 19, 26, 32, 39, 45, 51, 57, 63] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[63, 69, 76, 82, 89, 95, 102, 108, 115, 121, 128, 134, 242, 261, 268] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 53610
  | some (.inl i) => (#[-1, -3, -4, -5, -7, -9, -11, -13, -15, -17] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 2, 0, -2, -4, -6, -8, 0, 0, -1] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P001
