/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P096
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[18, 22, 34, 94, 104, 108, 113, 117, 118, 122] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 33, 38, 109, 118, 122, 127, 131, 133, 138, 150, 225, 246, 267, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 45834
  | some (.inl i) => (#[-1, -2, -2, -3, -5, -6, -6, -7, -9, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 5, 4, 2, 1, 1, 1, 0, 0, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P096
