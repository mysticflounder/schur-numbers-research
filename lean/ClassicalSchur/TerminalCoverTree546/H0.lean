/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalCoverSound546
import ClassicalSchur.TerminalCoverTree546.H0S00
import ClassicalSchur.TerminalCoverTree546.H0S01
import ClassicalSchur.TerminalCoverTree546.H0S02
import ClassicalSchur.TerminalCoverTree546.H0A00
import ClassicalSchur.TerminalCoverTree546.H0A01
import ClassicalSchur.TerminalCoverTree546.H0A02
import ClassicalSchur.TerminalCoverTree546.H0A03
import ClassicalSchur.TerminalCoverTree546.H0A04
import ClassicalSchur.TerminalCoverTree546.H0A05
import ClassicalSchur.TerminalCoverTree546.H0A06

namespace ClassicalSchur.TerminalCoverTree546.H0
open TerminalCoverCheck546

open TerminalCoverSound546

set_option exponentiation.threshold 300 in
/-- Every sum-free choice of 0 entries up to 136 and 4 above lies in an arc. -/
theorem closed {D : Multiset ℕ} (hD : Free D) (hpos : ∀ x ∈ D, 1 ≤ x) (hf : Fits [0xffffffffffffffffffffffffffffffffff00000000000000000000000000000000004] D) :
    ∃ i < 2573, ∀ x ∈ D, (TerminalChecker546.lane table 273 i).testBit x = true := by
  by_contra hn
  push Not at hn
  have hT : Missed table D := by
    intro i
    by_cases hi : i < 2573
    · obtain ⟨x, hx, h⟩ := hn i hi
      exact ⟨x, hx, Bool.eq_false_iff.mpr h⟩
    · obtain ⟨x, hx, -⟩ := hn 0 (by norm_num)
      refine ⟨x, hx, ?_⟩
      have h0 : table >>> (273 * 2573) = 0 := by decide +kernel
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 2573 ≤ i by omega)
      have h2 : TerminalChecker546.lane table 273 (2573 + t) = 0 := by
        change table >>> (273 * (2573 + t)) % 2 ^ 273 = 0
        rw [Nat.mul_add, Nat.shiftRight_add, h0, Nat.zero_shiftRight, Nat.zero_mod]
      rw [h2, Nat.zero_testBit]
  have h : Alive D stack0 := ⟨_, List.mem_cons_self, hf⟩
  have h := shard_sound hD hpos hT shard0 h
  have h := shard_sound hD hpos hT shard1 h
  have h := shard_sound hD hpos hT shard2 h
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

theorem arc {i : ℕ} (hi : i < 2573) : Arc 258 table i := by
  have h : 0 ≤ i ∧ i < 400 ∨ 400 ≤ i ∧ i < 800 ∨ 800 ≤ i ∧ i < 1200 ∨ 1200 ≤ i ∧ i < 1600 ∨ 1600 ≤ i ∧ i < 2000 ∨ 2000 ≤ i ∧ i < 2400 ∨ 2400 ≤ i ∧ i < 2573 := by omega
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 0 ≤ i by omega)
    exact arcs_sound codes0 0 arcs0 k (by rw [length0]; omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 400 ≤ i by omega)
    exact arcs_sound codes1 400 arcs1 k (by rw [length1]; omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 800 ≤ i by omega)
    exact arcs_sound codes2 800 arcs2 k (by rw [length2]; omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1200 ≤ i by omega)
    exact arcs_sound codes3 1200 arcs3 k (by rw [length3]; omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1600 ≤ i by omega)
    exact arcs_sound codes4 1600 arcs4 k (by rw [length4]; omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2000 ≤ i by omega)
    exact arcs_sound codes5 2000 arcs5 k (by rw [length5]; omega)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2400 ≤ i by omega)
    exact arcs_sound codes6 2400 arcs6 k (by rw [length6]; omega)

end ClassicalSchur.TerminalCoverTree546.H0
