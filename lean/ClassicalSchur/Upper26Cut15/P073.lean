/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P073
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[23, 28, 43, 90, 101, 107, 112, 117, 118, 122] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 39, 44, 105, 116, 121, 126, 132, 134, 139, 155, 217, 243, 267, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 46563
  | some (.inl i) => (#[-1, -1, -2, -3, -5, -6, -6, -8, -9, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 4, 4, 2, 1, 1, 1, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P073
