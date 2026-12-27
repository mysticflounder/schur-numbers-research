/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SplitLoss545
import ClassicalSchur.SplitEndpointExamplesSwitches

/-! A sharp example in the same notation as the bound. -/
namespace ClassicalSchur.SplitRecord545

open Locked545 ModularSplitBound545 SplitEndpointExamples
attribute [local irreducible] modularPairs splitLabels

theorem of_matching_labels {w v : Nat → Fin 6} (hs : splitLabels w = splitLabels v)
    (he : ∀ p ∈ splitLabels w, w p = v p ∧ w (546-p) = v (546-p)) :
    SameRecord w v (Equiv.refl _) := by
  intro x hx hu
  have low (p : Nat) (a : 1 ≤ p) (b : p ≤ 272) :
      (w p ≠ w (546-p) ↔ v p ≠ v (546-p)) ∧
      (w p ≠ w (546-p) → w p = v p ∧ w (546-p) = v (546-p)) := by
    have hmem : p ∈ splitLabels w ↔ p ∈ splitLabels v := by rw [hs]
    simp only [mem_splitLabels, a, b, true_and] at hmem
    exact ⟨hmem, fun h => he p (mem_splitLabels.mpr ⟨a,b,h⟩)⟩
  rcases lt_trichotomy x 273 with h | h | h
  · have hh := low x hx (by omega)
    exact ⟨hh.1, fun s => (hh.2 s).1.symm⟩
  · subst x
    simp
  · have hh := low (546-x) (by omega) (by omega)
    rw [show 546-(546-x) = x by omega] at hh
    exact ⟨⟨fun s => (hh.1.mp s.symm).symm, fun s => (hh.1.mpr s.symm).symm⟩,
      fun s => (hh.2 s.symm).2.symm⟩

theorem six_attained :
    SameRecord high low (Equiv.refl _) ∧
    (modularPairs high \ modularPairs low).card = 6 ∧
    Nat.dist (modularPairs high).card (modularPairs low).card = 6 := by
  refine ⟨(of_matching_labels same_record.1 same_record.2).symm,
    high_to_low_loss.2, ?_⟩
  rw [low_count, high_count]
  decide

/-- The same record at eight splits permits all seven counts. -/
theorem counts_seven_to_thirteen (b : Nat) (hb : 7 ≤ b) (hb' : b ≤ 13) :
    ∃ w, Completes cores[8]! w ∧ SchurColoring 545 w ∧
      SameRecord w low (Equiv.refl _) ∧ (modularPairs w).card = b := by
  have hex : ∃ n : Fin 64, 7 + Switches.bits n.val = b := by
    interval_cases b <;> decide +kernel
  obtain ⟨n,hn⟩ := hex
  obtain ⟨hc,hp,hs,he,hb''⟩ := Switches.all_switches n n.isLt
  exact ⟨_,hc,hp,of_matching_labels (hs.trans low_labels.symm)
    (fun p hm => he p (hs ▸ hm)),hb''.trans hn⟩

end ClassicalSchur.SplitRecord545
