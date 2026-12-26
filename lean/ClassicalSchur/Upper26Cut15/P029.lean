/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P029
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[24, 35, 37, 55, 81, 91, 101, 111, 112, 122] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[16, 42, 53, 71, 97, 107, 117, 127, 130, 139, 175, 218, 227, 261, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 49722
  | some (.inl i) => (#[0, 0, -2, -4, -5, -7, -9, -10, -12, -12] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 2, 1, -1, -1, 0, 1, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P029
