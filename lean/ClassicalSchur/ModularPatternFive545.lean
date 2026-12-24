/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.UnitFeasibility545

/-!
# The pattern-five fixed-split examples

The packed base word is the pattern-5 row of
`research/edit-bound-545/modular-counterexamples.tsv`. Colours in that TSV
are 1–6; Lean uses 0–5. Each of the five booleans says whether to keep
colour 2 at a listed edit group.
-/

namespace ClassicalSchur.Locked545.ModularPatternFive
open ImageCheck

private def basePacked : Nat :=
  245426259112619971655035193273194600314876812672182253965172899103967863542692106805747880814084886769489085078062697024922465756372616081175019028882281449739065600526946252080552246148648868756745674411355890177355132023407639459279612754151764735997054222717421660093125927033770773793239893049960131327729881204254896953487542108316894638807521820526613236534939514621697227853797534387183344544787212353887677966247171562891136418705747681057696719945211871533697823791151101296211207232

/-- One of the 32 explicitly specified words. -/
def word (a d u v t : Bool) (i : Nat) : Fin 6 :=
  if !a && i == 528 then 2
  else if !d && i == 485 then 4
  else if !u && (i == 121 || i == 425) then 2
  else if !v && (i == 294 || i == 252) then 2
  else if !t && (i == 467 || i == 79) then 2
  else readWord basePacked i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem base_checked :
    checkFixed (word true true true true true) 1 cores[4]! = true ∧
    checkProper (word true true true true true) = true := by
  decide +kernel

/-- The unedited pattern-five example is proper and respects its pins. -/
theorem base_witness :
    Completes cores[4]! (word true true true true true) ∧
    SchurColoring 545 (word true true true true true) :=
  ⟨checkFixed_sound base_checked.1, checkProper_sound base_checked.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_changed_checked :
    checkFixed (word false false false false false) 1 cores[4]! = true ∧
    checkProper (word false false false false false) = true := by
  decide +kernel

/-- The example after all five edit groups are changed. -/
theorem all_changed_witness :
    Completes cores[4]! (word false false false false false) ∧
    SchurColoring 545 (word false false false false false) :=
  ⟨checkFixed_sound all_changed_checked.1, checkProper_sound all_changed_checked.2⟩

/-- Finite checker for precisely the four given split representatives. -/
def checkSplits (w : ℕ → Fin 6) : Bool :=
  (List.range 272).all fun j =>
    (w (j + 1) != w (546 - (j + 1))) ==
      ([18, 61, 182, 191] : List ℕ).contains (j + 1)

/-- A successful split check identifies exactly these four representatives. -/
theorem checkSplits_sound {w : ℕ → Fin 6} (h : checkSplits w = true)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 272) :
    (w i ≠ w (546 - i)) ↔ i = 18 ∨ i = 61 ∨ i = 182 ∨ i = 191 := by
  have ht := List.all_eq_true.mp h (i - 1) (List.mem_range.mpr (by omega))
  have heq : (w i != w (546 - i)) = ([18, 61, 182, 191] : List ℕ).contains i := by
    simpa [Nat.sub_add_cancel hi] using ht
  have heq' := congrArg (fun b : Bool => b = true) heq
  simpa using heq'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem every_choice_checked (a d u v t : Bool) :
    checkFixed (word a d u v t) 1 cores[4]! = true ∧
      checkProper (word a d u v t) = true ∧
      checkSplits (word a d u v t) = true := by
  cases a <;> cases d <;> cases u <;> cases v <;> cases t <;> decide +kernel

/-- Every edit choice is proper and respects the pins of pattern five. -/
theorem every_choice_witness (a d u v t : Bool) :
    Completes cores[4]! (word a d u v t) ∧
      SchurColoring 545 (word a d u v t) ∧
      checkSplits (word a d u v t) = true := by
  obtain ⟨hfix, hproper, hsplit⟩ := every_choice_checked a d u v t
  exact ⟨checkFixed_sound hfix, checkProper_sound hproper, hsplit⟩

/-- The eight candidate pairs, activated by the five indicated colour tests. -/
def signature (a d u v t : Bool) : Finset (ℕ × ℕ) :=
  {(191, 364), (355, 355)} ∪
    (if a then {(182, 528), (355, 528)} else ∅) ∪
    (if d then {(485, 485)} else ∅) ∪
    (if d && u then {(182, 485)} else ∅) ∪
    (if d && v then {(355, 485)} else ∅) ∪
    (if a && d && t then {(485, 528)} else ∅)

/-- Boolean indicators as natural numbers. -/
def indicator (x : Bool) : ℕ := if x then 1 else 0

/-- Cardinality of the displayed candidate set. -/
theorem signature_card (a d u v t : Bool) :
    (signature a d u v t).card =
      2 + 2 * indicator a + indicator d * (1 + indicator u + indicator v) +
        indicator a * indicator d * indicator t := by
  cases a <;> cases d <;> cases u <;> cases v <;> cases t <;> decide +kernel

/-- All 32 assignments of the five tests. -/
def choices : List (Bool × Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun d =>
    [false, true].flatMap fun u => [false, true].flatMap fun v =>
      [false, true].map fun t => (a, d, u, v, t)

/-- The 32 choices produce exactly 14 different candidate sets. -/
theorem signatures_fourteen :
    ((choices.map fun (a,d,u,v,t) => signature a d u v t).eraseDups).length = 14 := by
  decide +kernel

end ClassicalSchur.Locked545.ModularPatternFive
