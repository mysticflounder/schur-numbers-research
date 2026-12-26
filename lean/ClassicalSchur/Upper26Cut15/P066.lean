/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P066
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[25, 31, 47, 88, 100, 106, 112, 117, 118, 123] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[14, 41, 47, 103, 115, 121, 126, 132, 134, 140, 157, 213, 242, 266, 272] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 46806
  | some (.inl i) => (#[0, 0, -2, -3, -5, -6, -6, -8, -9, -10] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 10, 8, 6, 5, 4, 4, 2, 1, 1, 1, 0, -2, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P066
