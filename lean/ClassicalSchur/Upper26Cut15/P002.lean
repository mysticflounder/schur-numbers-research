/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cuts

namespace Upper26CutShard.P002
open ClassicalSchur.Upper26Cuts

def low : Fin 10 → ℤ := fun i => (#[4, 88, 93, 98, 103, 108, 113, 117, 122, 126] : Array ℤ)[i.val]!
def high : Fin 15 → ℤ := fun i => (#[42, 47, 135, 140, 144, 149, 154, 159, 164, 169, 174, 179, 251, 264, 269] : Array ℤ)[i.val]!

def expected : Coeff 10 15 := fun k => match k with
  | none => 35871
  | some (.inl i) => (#[-2, 4, 3, 2, 1, 0, -1, -3, -5, -7] : Array ℤ)[i.val]!
  | some (.inr i) => (#[14, 12, 14, 13, 12, 11, 10, 9, 7, 5, 3, 1, 1, -1, -3] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient : profileCut low high = expected := by
  decide +kernel

end Upper26CutShard.P002
