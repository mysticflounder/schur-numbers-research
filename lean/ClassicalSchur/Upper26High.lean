/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Parity
import ClassicalSchur.Upper26HighCapacity

/-! # High-site count for size-26 maximal classes

Combining the parity count and the high-site capacity gives a first bound of sixteen.
-/

namespace ClassicalSchur.Upper26High
open Finset TerminalInsert546 TerminalParity1779 Upper26Parity

/-- A maximal sum-free class of size 26 containing 546 has at most sixteen
members strictly between 273 and 546. -/
theorem high_at_most_sixteen {B : Finset ℕ} (hcard : B.card = 26)
    (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    (highSites 546 B).card ≤ 16 := by
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun x hx => mem_Icc.mp (hm.1.1 hx)
  have hblocked : TerminalParity1779.Covered 546 B := by
    intro z hl hu
    refine (TerminalInsert546.coverage B hB hm.1.2 z hl hu).resolve_left ?_
    intro hz
    obtain ⟨hi, hn, hs⟩ := TerminalInsert546.mem_free.mp hz
    have sub : insert z B ⊆ B := hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B)
    exact hn (sub (mem_insert_self _ _))
  have hodd := odd_count_of_maximal hcard h546 hm
  let O := (B.erase 546).filter fun x => x % 2 = 1
  let E := B.filter fun x => x % 2 = 0
  have heq : ∑ x ∈ B.erase 546, x % 2 = O.card := by
    change ∑ x ∈ B.erase 546, x % 2 = ((B.erase 546).filter fun x => x % 2 = 1).card
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro x _
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  rw [heq] at hodd
  have hdisjoint : Disjoint E O := by
    apply disjoint_left.mpr
    intro x hx hy
    have hxe := (mem_filter.mp hx).2
    have hxo := (mem_filter.mp hy).2
    omega
  have hsubset : E ∪ O ⊆ B := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (mem_filter.mp hx).1
    · exact (mem_erase.mp (mem_filter.mp hx).1).2
  have hEO := card_le_card hsubset
  rw [card_union_of_disjoint hdisjoint, hcard] at hEO
  have he : E.card ≤ 19 := by omega
  have hc := high_capacity (N := 546) h546 hB hblocked
  change 1092 + (highSites 546 B).card * ((highSites 546 B).card + 1) ≤
    2 * (B.card * B.card) + 2 * E.card at hc
  rw [hcard] at hc
  have hh : (highSites 546 B).card * ((highSites 546 B).card + 1) ≤ 298 := by omega
  have hnum : ∀ n : ℕ, 17 ≤ n → 306 ≤ n * (n + 1) := by
    intro n hn
    nlinarith
  by_contra h
  have hh' := hnum (highSites 546 B).card (by omega)
  omega

end ClassicalSchur.Upper26High
