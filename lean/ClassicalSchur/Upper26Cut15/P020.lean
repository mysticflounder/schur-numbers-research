/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P020
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[1, 15, 17, 42, 78, 92, 106, 119, 121, 134] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[17, 20, 34, 59, 96, 109, 123, 136, 138, 152, 202, 214, 226, 265, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 47292
  | some (.inl i) => (#[-2, -4, -6, -3, -5, -6, -7, -8, -9, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 4, 3, 2, 1, 1, -1, -3, 1, -1] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P020
