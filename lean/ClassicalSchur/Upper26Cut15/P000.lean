/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P000
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[11, 22, 33, 44, 55, 66, 77, 88, 99, 110] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[109, 120, 131, 142, 153, 164, 175, 186, 197, 208, 219, 230, 241, 252, 263] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 43647
  | some (.inl i) => (#[0, 0, -1, -2, -3, -4, -5, -6, -7, -8] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P000
