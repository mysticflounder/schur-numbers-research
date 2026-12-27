/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ModularSplitBound545

/-! Split records in `research/edit-bound-545/split-endpoints.md`.
The single permutation acts on both endpoints of every split. -/

namespace ClassicalSchur.SplitRecord545

def SameRecord (w v : Nat → Fin 6) (π : Equiv.Perm (Fin 6)) : Prop :=
  ∀ x, 1 ≤ x → x ≤ 545 →
    ((w x ≠ w (546 - x) ↔ v x ≠ v (546 - x)) ∧
      (w x ≠ w (546 - x) → v x = π (w x)))

theorem SameRecord.symm {w v : Nat → Fin 6} {π : Equiv.Perm (Fin 6)}
    (h : SameRecord w v π) : SameRecord v w π.symm := by
  intro x hx hu
  obtain ⟨hs, he⟩ := h x hx hu
  exact ⟨hs.symm, fun hv => by rw [he (hs.mpr hv), π.symm_apply_apply]⟩

end ClassicalSchur.SplitRecord545
