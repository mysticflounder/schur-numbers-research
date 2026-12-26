/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P013
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 21, 24, 26, 46, 65, 85, 104, 106, 126] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[20, 23, 43, 46, 65, 85, 104, 123, 126, 145, 220, 237, 254, 269, 271] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 47535
  | some (.inl i) => (#[-2, -2, -3, -4, -5, -7, -9, -10, -12, -12] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 2, 1, -1, -1, 2, 1, 1, 1, 0] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P013
