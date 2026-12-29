/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.OddBase

namespace OddAudit
open Finset

private theorem perm_sum {b c : List ℕ} (hp : b.Perm c) (f : ℕ → ℕ) :
    (b.map f).sum = (c.map f).sum :=
  (hp.map f).sum_eq

theorem perm_odd {n : ℕ} {b c : List ℕ} (hp : b.Perm c) (h : Possible n b) :
    Possible n c := by
  obtain ⟨a,ha,hr,H⟩ := h
  refine ⟨a,ha,hr,fun w => ?_⟩
  rw [H w]
  simp only [perm_sum hp]

theorem perm_normal {b c : List ℕ} (hp : b.Perm c) (h : Normal b) :
    Normal c := by
  intro u hu hu'
  simpa only [cost, perm_sum hp] using h u hu hu'

private theorem project_sum (w : ℕ → ℕ) :
    (273 / 39) * (∑ z ∈ range 39, w (z % 13)) = (273 / 13) * (∑ z ∈ range 13, w z) := by
  have hs (d : ℕ) (hd : d = 0 ∨ d = 13 ∨ d = 26) :
      (∑ z ∈ range 13, w ((d + z) % 13)) = ∑ z ∈ range 13, w z := by
    apply sum_congr rfl
    intro z hz
    have := mem_range.mp hz
    congr 1
    omega
  have h0 := hs 0 (by simp)
  simp only [Nat.zero_add] at h0
  rw [show 39 = 26 + 13 from rfl, sum_range_add, show 26 = 13 + 13 from rfl,
      sum_range_add, h0, hs 13 (by simp), hs 26 (by simp)]
  omega

theorem project_odd {b : List ℕ} (hr : ∀ y ∈ b, y < 39) (h : Possible 39 b) :
    Possible 13 (b.map fun y => y % 13) := by
  obtain ⟨a,ha,hra,H⟩ := h
  refine ⟨a.map (fun x => x % 13), by simpa using ha, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact Nat.mod_lt x (by decide)
  intro w
  rw [← project_sum w, H (fun z => w (z % 13))]
  simp only [List.map_map, Function.comp_def, Nat.zero_mod]
  congr 1
  · congr 2
    apply List.map_congr_left
    intro y hy
    have := hr y hy
    congr 1
    omega
  · congr 1
    apply List.map_congr_left
    intro x hx
    have hxr := hra x hx
    congr 1
    · congr 2
      omega
    · congr 1
      apply List.map_congr_left
      intro y hy
      have hyr := hr y hy
      congr 2 <;> omega

end OddAudit
