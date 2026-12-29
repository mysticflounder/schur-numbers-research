/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.CapScreen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Capacity26
open Finset

/-- The full odd target count. -/
private theorem all_odd (n : ℕ → ℕ) :
    bound false 1 n + 2 * n 2 * n 5 =
      4 * (n 0 + n 1 + n 2) + 4 * (n 0 + n 1 + n 2) * (n 3 + n 4 + n 5) +
      2 * (n 3 + n 4 + n 5) := by
  norm_num [bound, row, first, second, level, parity]
  ring

/-- Extra diagonal slots on both sides cancel. -/
private theorem all_even (n : ℕ → ℕ) :
    bound false 0 n + n 2 * (n 2 + 1) + n 5 * (n 5 + 1) =
      6 * (n 3 + n 4 + n 5) + 2 * (n 0 + n 1 + n 2) * (n 0 + n 1 + n 2) +
      2 * (n 3 + n 4 + n 5) * (n 3 + n 4 + n 5) +
      (n 0 + n 1 + n 2 + n 3 + n 4 + n 5) := by
  norm_num [bound, row, first, second, level, parity]
  ring

private theorem high_odd (n : ℕ → ℕ) :
    bound true 1 n + 2 * n 0 * n 3 =
      2 * (n 0 + n 1 + n 2 + (n 0 + n 1) * (n 3 + n 4) +
      (n 0 + n 1 + n 0) * n 5 + (n 3 + n 4 + n 3) * n 2) := by
  norm_num [bound, row, first, second, level, parity]
  ring

private theorem high_even (n : ℕ → ℕ) :
    bound true 0 n + n 0 * (n 0 + 1) + n 3 * (n 3 + 1) =
      2 * (n 3 + n 4 + n 5) + (n 0 + n 1) * (n 0 + n 1 + 1) +
      (n 3 + n 4) * (n 3 + n 4 + 1) +
      2 * ((n 0 + n 1 + n 0) * n 2 + (n 3 + n 4 + n 3) * n 5) := by
  norm_num [bound, row, first, second, level, parity]
  ring

theorem conditions (n : ℕ → ℕ)
    (q r s : ℕ) (hq : q ≤ 14) (hlo : 1 ≤ q) (hr : r ≤ 25-q) (hs : s ≤ q)
    (hne : r+s ≠ 19)
    (hr' : n 0 + n 1 = r) (ha' : n 3 + n 4 = 25-q-r)
    (hs' : n 2 = s) (hb' : n 5 = q-s)
    (hc : ∀ (h : Bool) (p : ℕ), p ≤ 1 →
      (if h then 272 else 544) + 25 * extra h p ≤ bound h p n) :
    (q,r,s) ∈ remaining := by
  have tot : n 0 + n 1 + n 2 + n 3 + n 4 + n 5 = 25 := by omega
  have ao := all_odd n
  have ae := all_even n
  have ho := high_odd n
  have he := high_even n
  rw [tot] at ae
  rw [hr',ha',hs',hb'] at ao ae ho he
  rw [Nat.mul_assoc 2 (n 0) (n 3)] at ho
  have c₁ := hc false 1 (by decide)
  have c₂ := hc false 0 (by decide)
  have c₃ := hc true 1 (by decide)
  have c₄ := hc true 0 (by decide)
  simp [extra] at c₁ c₂ c₃ c₄
  have ok : keep q r s = true := by
    unfold keep
    simp only [Bool.and_eq_true]
    refine ⟨?_, List.any_eq_true.mpr ⟨n 0, List.mem_range.mpr (by omega), ?_⟩⟩
    · unfold globalSat
      apply decide_eq_true
      exact ⟨hlo,hne,by omega,by omega⟩
    · refine List.any_eq_true.mpr ⟨n 3, List.mem_range.mpr (by omega), ?_⟩
      unfold localSat
      apply decide_eq_true
      exact ⟨by omega,by omega⟩
  exact List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨(r,s), List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ok⟩, rfl⟩⟩, rfl⟩⟩

end Capacity26
