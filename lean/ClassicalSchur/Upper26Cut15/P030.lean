/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P030
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[24, 34, 43, 61, 86, 96, 106, 115, 117, 126] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[16, 41, 51, 77, 102, 112, 122, 131, 134, 143, 178, 219, 228, 262, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 48264
  | some (.inl i) => (#[0, 0, -2, -4, -5, -7, -8, -8, -10, -11] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 3, 3, 1, 0, 0, 1, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P030
