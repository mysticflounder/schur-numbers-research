/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalCoverSound546
import ClassicalSchur.TerminalCoverTree546.H2S00
import ClassicalSchur.TerminalCoverTree546.H2S01
import ClassicalSchur.TerminalCoverTree546.H2S02
import ClassicalSchur.TerminalCoverTree546.H2S03
import ClassicalSchur.TerminalCoverTree546.H2S04
import ClassicalSchur.TerminalCoverTree546.H2S05
import ClassicalSchur.TerminalCoverTree546.H2S06
import ClassicalSchur.TerminalCoverTree546.H2S07
import ClassicalSchur.TerminalCoverTree546.H2S08
import ClassicalSchur.TerminalCoverTree546.H2S09
import ClassicalSchur.TerminalCoverTree546.H2S10
import ClassicalSchur.TerminalCoverTree546.H2S11
import ClassicalSchur.TerminalCoverTree546.H2S12
import ClassicalSchur.TerminalCoverTree546.H2S13
import ClassicalSchur.TerminalCoverTree546.H2S14
import ClassicalSchur.TerminalCoverTree546.H2S15
import ClassicalSchur.TerminalCoverTree546.H2S16
import ClassicalSchur.TerminalCoverTree546.H2S17
import ClassicalSchur.TerminalCoverTree546.H2S18
import ClassicalSchur.TerminalCoverTree546.H2S19
import ClassicalSchur.TerminalCoverTree546.H2S20
import ClassicalSchur.TerminalCoverTree546.H2S21
import ClassicalSchur.TerminalCoverTree546.H2S22
import ClassicalSchur.TerminalCoverTree546.H2S23
import ClassicalSchur.TerminalCoverTree546.H2S24
import ClassicalSchur.TerminalCoverTree546.H2A00
import ClassicalSchur.TerminalCoverTree546.H2A01
import ClassicalSchur.TerminalCoverTree546.H2A02
import ClassicalSchur.TerminalCoverTree546.H2A03
import ClassicalSchur.TerminalCoverTree546.H2A04
import ClassicalSchur.TerminalCoverTree546.H2A05
import ClassicalSchur.TerminalCoverTree546.H2A06
import ClassicalSchur.TerminalCoverTree546.H2A07

namespace ClassicalSchur.TerminalCoverTree546.H2
open TerminalCoverCheck546

open TerminalCoverSound546

set_option exponentiation.threshold 300 in
/-- Every sum-free choice of 2 entries up to 136 and 2 above lies in an arc. -/
theorem closed {D : Multiset ℕ} (hD : Free D) (hpos : ∀ x ∈ D, 1 ≤ x) (hf : Fits [0xffffffffffffffffffffffffffffffffff2, 0xffffffffffffffffffffffffffffffffff00000000000000000000000000000000002] D) :
    ∃ i < 3186, ∀ x ∈ D, (TerminalChecker546.lane table 273 i).testBit x = true := by
  by_contra hn
  push Not at hn
  have hT : Missed table D := by
    intro i
    by_cases hi : i < 3186
    · obtain ⟨x, hx, h⟩ := hn i hi
      exact ⟨x, hx, Bool.eq_false_iff.mpr h⟩
    · obtain ⟨x, hx, -⟩ := hn 0 (by norm_num)
      refine ⟨x, hx, ?_⟩
      have h0 : table >>> (273 * 3186) = 0 := by decide +kernel
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 3186 ≤ i by omega)
      have h2 : TerminalChecker546.lane table 273 (3186 + t) = 0 := by
        change table >>> (273 * (3186 + t)) % 2 ^ 273 = 0
        rw [Nat.mul_add, Nat.shiftRight_add, h0, Nat.zero_shiftRight, Nat.zero_mod]
      rw [h2, Nat.zero_testBit]
  have h : Alive D stack0 := ⟨_, List.mem_cons_self, hf⟩
  have h := shard_sound hD hpos hT shard0 h
  have h := shard_sound hD hpos hT shard1 h
  have h := shard_sound hD hpos hT shard2 h
  have h := shard_sound hD hpos hT shard3 h
  have h := shard_sound hD hpos hT shard4 h
  have h := shard_sound hD hpos hT shard5 h
  have h := shard_sound hD hpos hT shard6 h
  have h := shard_sound hD hpos hT shard7 h
  have h := shard_sound hD hpos hT shard8 h
  have h := shard_sound hD hpos hT shard9 h
  have h := shard_sound hD hpos hT shard10 h
  have h := shard_sound hD hpos hT shard11 h
  have h := shard_sound hD hpos hT shard12 h
  have h := shard_sound hD hpos hT shard13 h
  have h := shard_sound hD hpos hT shard14 h
  have h := shard_sound hD hpos hT shard15 h
  have h := shard_sound hD hpos hT shard16 h
  have h := shard_sound hD hpos hT shard17 h
  have h := shard_sound hD hpos hT shard18 h
  have h := shard_sound hD hpos hT shard19 h
  have h := shard_sound hD hpos hT shard20 h
  have h := shard_sound hD hpos hT shard21 h
  have h := shard_sound hD hpos hT shard22 h
  have h := shard_sound hD hpos hT shard23 h
  have h := shard_sound hD hpos hT shard24 h
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

theorem arc {i : ℕ} (hi : i < 3186) : Arc 260 table i := by
  have h : 0 ≤ i ∧ i < 400 ∨ 400 ≤ i ∧ i < 800 ∨ 800 ≤ i ∧ i < 1200 ∨ 1200 ≤ i ∧ i < 1600 ∨ 1600 ≤ i ∧ i < 2000 ∨ 2000 ≤ i ∧ i < 2400 ∨ 2400 ≤ i ∧ i < 2800 ∨ 2800 ≤ i ∧ i < 3186 := by omega
  rcases h with h | h | h | h | h | h | h | h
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
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2800 ≤ i by omega)
    exact arcs_sound codes7 2800 arcs7 k (by rw [length7]; omega)

end ClassicalSchur.TerminalCoverTree546.H2
