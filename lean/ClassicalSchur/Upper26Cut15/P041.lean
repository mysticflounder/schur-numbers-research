/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P041
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[18, 26, 50, 75, 94, 101, 109, 117, 118, 125] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[15, 34, 42, 90, 109, 117, 125, 132, 135, 142, 168, 199, 235, 264, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 47778
  | some (.inl i) => (#[-1, -2, -2, -4, -5, -7, -7, -8, -10, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 3, 3, 2, 0, 0, 0, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P041
