/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Base

/-! Count the unordered Schur sums on the common domain in
`research/rule90-546/intersection.md`, retaining equal summands. -/

namespace ClassicalSchur.Rule90

open Finset

private def marked (x : ℕ) : Bool :=
  decide (1 ≤ x ∧ x ≤ 544 ∧ (x % 8 = 0 ∨ 4 ≤ x % 8 ∨ (x % 8 = 1 ∧ x ≤ 280)))

private theorem marked_spec (x : ℕ) : marked x = true ↔ x ∈ D := by
  simp only [marked, decide_eq_true_eq, mem_D]

private def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => tally f i + f i

private theorem tally_D (f : ℕ → ℕ) :
    tally (fun i => if marked i then f i else 0) 545 = ∑ i ∈ D, f i := by
  have aux (n : ℕ) : tally (fun i => if marked i then f i else 0) n =
      ∑ i ∈ range n, if marked i then f i else 0 := by
    induction n with
    | zero => simp [tally]
    | succ n ih => rw [tally, ih, sum_range_succ]
  rw [aux, ← sum_filter]
  have h : (range 545).filter (fun i => marked i) = D := by
    ext i
    rw [mem_filter, mem_range, marked_spec, mem_D]
    omega
  rw [h]

private def row (x : ℕ) : ℕ :=
  tally (fun y => if marked y then
      (if x ≤ y ∧ marked (x+y) then 1 else 0)
    else 0) 545

private theorem row_spec (x : ℕ) :
    row x = (D.filter fun y => x ≤ y ∧ x+y ∈ D).card := by
  unfold row
  rw [tally_D, card_filter]
  simp only [marked_spec]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem count_check :
    tally (fun x => if marked x then row x else 0) 545 = 26656 := by
  decide +kernel

/-- Each sum is counted once with its smaller summand first. -/
theorem unordered_sum_count :
    (∑ x ∈ D, (D.filter fun y => x ≤ y ∧ x+y ∈ D).card) = 26656 := by
  simpa only [tally_D, row_spec] using count_check

end ClassicalSchur.Rule90
