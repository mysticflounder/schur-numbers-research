/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P069
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[24, 30, 45, 94, 107, 112, 117, 123, 124, 129] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 40, 45, 109, 121, 126, 132, 137, 139, 145, 161, 215, 243, 266, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 43647
  | some (.inl i) => (#[0, 0, -2, -3, -2, -3, -5, -5, -7, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 9, 7, 7, 6, 4, 2, 1, 1, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P069
