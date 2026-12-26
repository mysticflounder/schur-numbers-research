/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P003
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[4, 67, 71, 76, 80, 84, 88, 91, 95, 160] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[35, 40, 106, 110, 114, 118, 122, 126, 130, 192, 196, 201, 255, 266, 270] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 45531
  | some (.inl i) => (#[-2, 2, 0, -2, -4, -6, -8, -10, -12, -5] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 11, 9, 7, 5, 3, 1, -1, 5, 3, 1, 1, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P003
