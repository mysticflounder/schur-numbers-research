/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P129
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[14, 26, 36, 97, 105, 109, 113, 116, 117, 120] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 28, 42, 112, 119, 123, 127, 130, 133, 136, 146, 224, 248, 268, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 47049
  | some (.inl i) => (#[-1, -1, -2, -4, -5, -6, -7, -8, -9, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 4, 3, 2, 1, 0, 1, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P129
