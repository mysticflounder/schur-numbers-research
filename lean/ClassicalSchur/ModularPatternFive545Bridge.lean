/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.ModularPatternFive545
import ClassicalSchur.ModularModel545Row05

/-! Relate the 32 words to the certified pattern-five modular row list. -/

namespace ClassicalSchur.Locked545.ModularPatternFive
open ModularModel

/-- The executable version of `ModularModel.holds`. -/
def rowHolds (w : ℕ → Fin 6) (r : Row) : Bool :=
  (sites r).all fun i => (w i).val == r.2.2

theorem rowHolds_iff (w : ℕ → Fin 6) (r : Row) :
    rowHolds w r = true ↔ holds w r := by
  simp [rowHolds, holds, List.all_eq_true]

/-- Wrapped rows that actually hold in a given word, projected to their pair. -/
def actualRows (w : ℕ → Fin 6) : Finset (ℕ × ℕ) :=
  ((Row5.rows.filter fun r => decide (546 < r.1 + r.2.1) && rowHolds w r).map
    fun r => (r.1, r.2.1)).toFinset

theorem actualRows_iff {w : ℕ → Fin 6} (hc : Completes cores[4]! w)
    (hp : SchurColoring 545 w) (x y : ℕ) :
    (x, y) ∈ actualRows w ↔ ModularPair w x y := by
  rw [Row5.formula hc hp]
  simp only [actualRows, List.mem_toFinset, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, rowHolds_iff]
  constructor
  · rintro ⟨⟨a,b,c⟩, ⟨hr, hw, hh⟩, he⟩
    cases he
    exact ⟨hw, c, hr, hh⟩
  · rintro ⟨hw,c,hr,hh⟩
    exact ⟨(x,y,c), ⟨hr,hw,hh⟩, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_rows_checked (a d u v t : Bool) :
    actualRows (word a d u v t) = signature a d u v t := by
  cases a <;> cases d <;> cases u <;> cases v <;> cases t <;> decide +kernel

/-- Each of the 32 words has precisely the displayed modular pairs. -/
theorem word_modular_pairs (a d u v t : Bool) (x y : ℕ) :
    ModularPair (word a d u v t) x y ↔ (x,y) ∈ signature a d u v t := by
  obtain ⟨hc, hp, _⟩ := every_choice_witness a d u v t
  rw [← actualRows_iff hc hp, all_rows_checked]

/-- The 32 proper completions have exactly these four split representatives. -/
theorem word_splits (a d u v t : Bool) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 272) :
    (word a d u v t i ≠ word a d u v t (546 - i)) ↔
      i = 18 ∨ i = 61 ∨ i = 182 ∨ i = 191 :=
  checkSplits_sound (every_choice_witness a d u v t).2.2 hi hi'

/-- The modular-pair count for each of the 32 explicit proper completions. -/
theorem word_modular_count (a d u v t : Bool) :
    (actualRows (word a d u v t)).card =
      2 + 2 * indicator a + indicator d * (1 + indicator u + indicator v) +
        indicator a * indicator d * indicator t := by
  rw [all_rows_checked]
  exact signature_card a d u v t

/-- The 32 proper completions attain exactly 14 distinct modular-pair sets. -/
theorem attained_modular_sets_fourteen :
    ((choices.map fun (a,d,u,v,t) => actualRows (word a d u v t)).eraseDups).length = 14 := by
  simpa only [all_rows_checked] using signatures_fourteen

end ClassicalSchur.Locked545.ModularPatternFive
