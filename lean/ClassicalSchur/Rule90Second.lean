/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90SecondNear

/-! Replay the distance certificate for the second near-colouring on the
375-site intersection, stored in `research/rule90-546/near-24140.txt`. -/

namespace ClassicalSchur.Rule90

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem secondTree_checked : Radius.check 46 second 0 secondTree = true := by
  decide +kernel

/-- A proper five-colouring differs from the displayed word on at least 46 sites. -/
theorem second_distance_ge {c : ℕ → Fin 5} (hc : Proper D c) :
    46 ≤ (D.filter fun x => c x ≠ second x).card := by
  have ha : Radius.Agrees c second 0 := by simp [Radius.Agrees]
  simpa [Radius.changes] using Radius.check_sound hc 46 second 0 secondTree ha secondTree_checked

/-- Any renaming of the five colours has the same lower bound. -/
theorem second_renamed_distance_ge {c : ℕ → Fin 5} (hc : Proper D c) (σ : Equiv.Perm (Fin 5)) :
    46 ≤ (D.filter fun x => σ (c x) ≠ second x).card :=
  second_distance_ge (c := σ ∘ c) fun x hx y hy hz he hf =>
    hc x hx y hy hz (σ.injective he) (σ.injective hf)

end ClassicalSchur.Rule90
