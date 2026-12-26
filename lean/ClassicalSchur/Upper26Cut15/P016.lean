/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P016
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 18, 20, 37, 81, 97, 114, 130, 132, 148] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[18, 20, 38, 54, 99, 115, 131, 147, 150, 166, 227, 242, 256, 269, 271] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 42675
  | some (.inl i) => (#[-1, -1, -3, -3, -4, -4, -5, -6, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 5, 3, 2, 3, 2, 1, 1, -1] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P016
