/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P087
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[20, 24, 37, 95, 105, 110, 115, 119, 120, 124] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 35, 40, 110, 120, 124, 129, 134, 136, 141, 154, 223, 245, 267, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44619
  | some (.inl i) => (#[-1, -1, -2, -3, -4, -4, -5, -7, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 6, 6, 5, 3, 2, 1, 1, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P087
