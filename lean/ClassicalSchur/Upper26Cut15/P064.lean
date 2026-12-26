/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P064
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[26, 32, 48, 83, 96, 102, 107, 113, 114, 119] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 42, 48, 98, 111, 117, 122, 128, 130, 136, 153, 211, 241, 266, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 49722
  | some (.inl i) => (#[0, -1, -2, -4, -5, -7, -9, -10, -11, -12] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 4, 2, 1, 0, -1, 0, 0, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P064
