/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P204
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[10, 33, 39, 102, 107, 111, 114, 117, 118, 120] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 24, 48, 116, 122, 124, 128, 131, 133, 136, 143, 217, 250, 269, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 46077
  | some (.inl i) => (#[-1, 0, -2, -3, -5, -5, -6, -7, -9, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 5, 4, 3, 1, 1, 1, 0, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P204
