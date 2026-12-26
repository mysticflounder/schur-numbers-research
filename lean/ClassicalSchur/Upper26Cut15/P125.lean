/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P125
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[14, 27, 37, 100, 108, 112, 116, 119, 120, 123] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[13, 29, 42, 115, 122, 126, 130, 134, 136, 140, 150, 223, 248, 268, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 44133
  | some (.inl i) => (#[-1, -1, -2, -3, -3, -4, -5, -6, -8, -9] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 7, 7, 6, 5, 4, 2, 1, 1, 0, -1, -2] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P125
