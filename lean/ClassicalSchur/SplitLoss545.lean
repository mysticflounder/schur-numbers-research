/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SplitLossData
import ClassicalSchur.SplitFamily545

/-! Variation of modular sums for a fixed split record in the locked
catalogue. No classification of all proper six-colour words is assumed. -/

namespace ClassicalSchur.SplitRecord545

open Locked545 Locked545.ModularModel ModularSplitBound545
attribute [local irreducible] modularPairs splitLabels

variable {k l : Fin 23} {w v : Nat → Fin 6} {π : Equiv.Perm (Fin 6)}

/-- At most six unordered sums of the first completion disappear in the second. -/
theorem lost_at_most_six
    (hw : Completes cores[k.val]! w) (hp : SchurColoring 545 w)
    (hv : Completes cores[l.val]! v) (hq : SchurColoring 545 v) (h : SameRecord w v π) :
    (modularPairs w \ modularPairs v).card ≤ 6 := by
  obtain rfl := SplitFamily.same_family hw hp hv hq h
  have dw := catalogue_domains k hw hp
  obtain ⟨bs,hb⟩ := SplitLoss.covered k
  refine SplitLoss.loss_bound dw (catalogue_domains k hv hq) hp hq h ?_ hb
  intro x y ha
  obtain ⟨c,hr,hc⟩ := (catalogue_formula k hw hp x y).mp (modularPairs_spec.mp ha)
  exact ⟨c,hr,(fires_clause dw _).mp hc⟩

/-- Absolute variation in the count for two proper locked completions. -/
theorem count_distance_le_six
    (hw : Completes cores[k.val]! w) (hp : SchurColoring 545 w)
    (hv : Completes cores[l.val]! v) (hq : SchurColoring 545 v) (h : SameRecord w v π) :
    Nat.dist (modularPairs w).card (modularPairs v).card ≤ 6 := by
  have a := lost_at_most_six hw hp hv hq h
  have b := lost_at_most_six hv hq hw hp h.symm
  have u : (modularPairs w).card ≤ (modularPairs w \ modularPairs v).card +
      (modularPairs v).card := Finset.card_le_card_sdiff_add_card
  have t : (modularPairs v).card ≤ (modularPairs v \ modularPairs w).card +
      (modularPairs w).card := Finset.card_le_card_sdiff_add_card
  unfold Nat.dist
  omega

end ClassicalSchur.SplitRecord545
