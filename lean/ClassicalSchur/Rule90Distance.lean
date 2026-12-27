/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Tree

/-! Replay the distance certificate for the near-colouring on the
375-site intersection in `research/rule90-546/intersection.md`. -/

namespace ClassicalSchur.Rule90

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem repairTree_checked : Radius.check 46 near 0 repairTree = true := by
  decide +kernel

/-- A proper five-colouring differs from the displayed word on at least 46 sites. -/
theorem distance_ge {c : ℕ → Fin 5} (hc : Proper D c) :
    46 ≤ (D.filter fun x => c x ≠ near x).card := by
  have ha : Radius.Agrees c near 0 := by simp [Radius.Agrees]
  simpa [Radius.changes] using Radius.check_sound hc 46 near 0 repairTree ha repairTree_checked

/-- Any renaming of the five colours has the same lower bound. -/
theorem renamed_distance_ge {c : ℕ → Fin 5} (hc : Proper D c) (σ : Equiv.Perm (Fin 5)) :
    46 ≤ (D.filter fun x => σ (c x) ≠ near x).card :=
  distance_ge (c := σ ∘ c) fun x hx y hy hz he hf =>
    hc x hx y hy hz (σ.injective he) (σ.injective hf)

end ClassicalSchur.Rule90
