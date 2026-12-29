/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Bridge
import Mathlib.Tactic.Linarith

/-! Odd-site capacity for a terminal set of size 26. -/
namespace OddAudit
open Finset

namespace Capacity
private theorem capacity (B X Y : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (hX : ∀ x ∈ B, x%2=1 → x ∈ X)
    (hY : ∀ y ∈ B, y%2≠1 → y ≠ 546 → y ∈ Y)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z % 2 = 1 → CoveredAt B z) :
    273 ≤ X.card + X.card + (X.card * Y.card + X.card * Y.card) + 1 + Y.card := by
  have h := Multiset.card_le_card (cover_hits B X Y hB hX hY hc)
  rw [card_val, targets_card] at h
  simpa [hits, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using h

end Capacity

/-- The odd capacity bound with the quadratic term on the left. -/
theorem odd_capacity (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z % 2 = 1 → CoveredAt B z) :
    let o := (B.filter fun x => x % 2 = 1).card
    273 + 2 * o ^ 2 ≤ 26 + 51 * o := by
  let X := B.filter fun x => x % 2 = 1
  let E := B.filter fun x => ¬ x % 2 = 1
  let Y := E.erase 546
  have hxy : X.card + Y.card = 25 := by
    have h := card_filter_add_card_filter_not (s := B) (fun x => x % 2 = 1)
    change X.card + E.card = B.card at h
    have hmem : 546 ∈ E := mem_filter.mpr ⟨h546, by decide⟩
    have hp : 0 < E.card := card_pos.mpr ⟨_, hmem⟩
    rw [show Y = E.erase 546 from rfl, card_erase_of_mem hmem]
    omega
  have h := Capacity.capacity B X Y hB
    (fun _ hm ho => mem_filter.mpr ⟨hm, ho⟩)
    (fun _ hm ho hn => mem_erase.mpr ⟨hn, mem_filter.mpr ⟨hm, ho⟩⟩) hc
  change 273 + 2 * X.card ^ 2 ≤ 26 + 51 * X.card
  nlinarith only [h, hxy, congrArg (fun n => X.card * n) hxy]

private theorem capacity_range (o : ℕ) (h : 273 + 2 * o ^ 2 ≤ 26 + 51 * o) :
    7 ≤ o ∧ o ≤ 19 := by
  have h' : (273 : ℤ) + 2 * (o : ℤ) ^ 2 ≤ 26 + 51 * (o : ℤ) := by exact_mod_cast h
  have hl : (6 : ℤ) < o := by nlinarith only [h', sq_nonneg ((o : ℤ) - 6)]
  have hu : (o : ℤ) ≤ 19 := by nlinarith only [h', sq_nonneg ((o : ℤ) - 19)]
  omega

/-- Odd-site coverage alone confines the odd count to the stated interval
    once the exact partition at 19 is excluded. -/
theorem odd_range (hno : NoOddPartition)
    (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z % 2 = 1 → CoveredAt B z) :
    let o := (B.filter fun x => x % 2 = 1).card
    7 ≤ o ∧ o ≤ 18 := by
  obtain ⟨hl, hu⟩ := capacity_range _ (odd_capacity B hB h546 hcard hc)
  refine ⟨hl, ?_⟩
  have hn : (B.filter fun x => x % 2 = 1).card ≠ 19 :=
    fun he => no_odd_coverage hno B hB h546 hcard he hc
  omega

end OddAudit
