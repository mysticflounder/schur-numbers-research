/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P017
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[2, 17, 20, 48, 90, 105, 121, 137, 138, 154] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[17, 20, 36, 65, 107, 123, 138, 153, 156, 171, 230, 243, 257, 269, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 41400
  | some (.inl i) => (#[-1, -1, -3, -3, -3, -4, -4, -5, -7, -7] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 9, 8, 6, 5, 4, 2, 3, 2, 1, 1, -1] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P017
