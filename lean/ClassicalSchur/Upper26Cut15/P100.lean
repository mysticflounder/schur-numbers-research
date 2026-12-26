/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P100
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[17, 22, 33, 98, 107, 111, 116, 120, 121, 124] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 32, 37, 112, 121, 125, 130, 134, 136, 141, 153, 226, 246, 267, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44133
  | some (.inl i) => (#[-1, -2, -2, -3, -4, -4, -5, -6, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 5, 3, 2, 1, 1, 0, 0, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P100
