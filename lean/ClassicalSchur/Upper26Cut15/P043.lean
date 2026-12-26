/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P043
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[17, 25, 48, 82, 101, 108, 116, 123, 124, 131] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 33, 41, 98, 116, 123, 131, 138, 140, 148, 173, 202, 236, 264, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44619
  | some (.inl i) => (#[-1, -2, -2, -3, -4, -4, -5, -6, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 5, 3, 2, 1, 0, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P043
