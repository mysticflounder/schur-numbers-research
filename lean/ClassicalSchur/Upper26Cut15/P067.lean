/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P067
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[25, 31, 47, 90, 103, 108, 114, 119, 120, 125] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 41, 46, 105, 117, 123, 128, 134, 136, 141, 158, 214, 242, 266, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 46077
  | some (.inl i) => (#[0, 0, -2, -3, -4, -5, -6, -7, -9, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 5, 4, 3, 2, 1, 1, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P067
