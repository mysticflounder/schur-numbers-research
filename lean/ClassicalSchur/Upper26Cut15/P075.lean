/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P075
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[22, 28, 42, 88, 99, 104, 109, 114, 115, 120] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 38, 43, 102, 114, 119, 124, 129, 131, 136, 152, 217, 243, 267, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 48021
  | some (.inl i) => (#[-1, -1, -2, -4, -5, -7, -8, -9, -10, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 3, 2, 1, 0, 0, 1, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P075
