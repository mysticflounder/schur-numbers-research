/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P058
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[29, 35, 53, 91, 105, 111, 117, 123, 124, 129] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 44, 51, 106, 120, 126, 132, 138, 140, 146, 165, 208, 241, 266, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44862
  | some (.inl i) => (#[1, -1, -2, -3, -3, -4, -5, -6, -7, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 8, 7, 6, 5, 4, 2, 1, 0, 0, -2, -4] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P058
