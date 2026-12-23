/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalSmall546
import ClassicalSchur.TerminalTree546.All

/-!
# The size-25 terminal class is impossible

The certificate shards exclude every split of the 24 remaining members into
low and high members with at least one high member.
-/

namespace ClassicalSchur.TerminalNoSmall546
open Finset TerminalChecker546 TerminalInequality546 TerminalSound546 TerminalRun546
open TerminalTables546 TerminalSaturation546

private theorem root_part {A : Finset ℕ} (hA : Good A) {q : ℕ} (hq : q ≤ 24)
    (h : (A.filter fun x => 272 < x).card = q) :
    Part A (cell 2 (24 - q) ++ (cell 3 q ++ [])) := by
  obtain ⟨r1, r2, r3, r4⟩ := root_ok
  have hsum := card_filter_add_card_filter_not (s := A) (fun x => x ≤ 272)
  simp only [not_le] at hsum
  rw [hA.card, h] at hsum
  refine part_cell (by norm_num) (by norm_num) (by omega) ?_ ?_ (by rw [r2]; omega) ?_
  · intro d hd
    rw [List.append_nil] at hd
    rw [mem_cell (by omega) hd, r2, r3]
    norm_num
  · intro x hx
    rw [r1]
    exact (hA.mem x hx).1
  · rw [r2]
    refine part_cell (by norm_num) (by norm_num) (by omega) (by simp) ?_ ?_ ?_
    · intro x hx
      have hx := mem_filter.mp hx
      have := hA.mem x hx.1
      omega
    · rw [r4, filter_true_of_mem fun x hx => (hA.mem x (mem_filter.mp hx).1).2.1]
      exact h
    · change filter _ _ = ∅
      rw [r4, filter_eq_empty_iff]
      intro x hx
      have := hA.mem x (mem_filter.mp hx).1
      omega

theorem noMaximal25 : TerminalSmall546.NoMaximal25 := by
  intro B hcard hB h546 hfree hcover ⟨z, hz, hzB⟩
  have hsum : ∀ x ∈ B, ∀ y ∈ B, x + y ≠ 546 := fun x hx y hy h =>
    hfree x hx y hy (h ▸ h546)
  have h273 : 273 ∉ B := fun h => hsum 273 h 273 h rfl
  have hA : Good (B.erase 546) :=
    { card := by rw [card_erase_of_mem h546, hcard]
      mem := fun x hx => by
        have h := mem_erase.mp hx
        have := hB x h.2
        exact ⟨this.1, by omega, fun e => h273 (e ▸ h.2)⟩
      sum := fun x hx y hy => hsum x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
      tokens := fun w => TerminalTokens546.cover w B hB h273 hcover }
  have hz := mem_Icc.mp hz
  have hpos : 0 < ((B.erase 546).filter fun x => 272 < x).card :=
    card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, hzB⟩, by omega⟩⟩
  have hle : ((B.erase 546).filter fun x => 272 < x).card ≤ 24 :=
    hA.card ▸ card_filter_le _ _
  have hp := root_part hA hle rfl
  refine TerminalTree546.closed hA ⟨(_, 0), ?_, hp, Nat.zero_le _⟩
  generalize ((B.erase 546).filter fun x => 272 < x).card = q at hpos hle
  interval_cases q <;> decide

/-- The size-25 terminal branch at 546 is closed. -/
theorem small : TerminalTwo546.Small :=
  TerminalSmall546.small_of_noMaximal25 noMaximal25

/-- No inclusion-maximal sum-free subset of [1,546] containing 546 has 25
members. No colouring is assumed. -/
theorem no_maximal_card_25 {B : Finset ℕ} (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B) :
    B.card ≠ 25 := by
  intro hcard
  have hb : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun _ h => mem_Icc.mp (hm.1.1 h)
  refine noMaximal25 B hcard hb h546 hm.1.2 (fun z hl hu => ?_)
    (TerminalHigh546.high_of_maximal h546 hm)
  refine (TerminalInsert546.coverage B hb hm.1.2 z hl hu).resolve_left fun hf => ?_
  obtain ⟨hi, hn, hs⟩ := TerminalInsert546.mem_free.mp hf
  exact hn (hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B) (mem_insert_self z B))

/-- S(6) = 545 follows from the exclusion of `Large` alone. -/
theorem schurNumber_six_of_large (hl : TerminalTwo546.Large) : schurNumber 6 = 545 :=
  TerminalTwo546.schurNumber_six_of_two small hl

end ClassicalSchur.TerminalNoSmall546
