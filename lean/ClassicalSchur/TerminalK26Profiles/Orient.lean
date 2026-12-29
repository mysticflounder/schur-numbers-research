/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat

namespace OddAudit

open Finset

-- Negating a site of residue 1 modulo 4 gives the oriented residue.
private def slot (z : ℕ) : ℕ :=
  if z % 4 = 3 then z % 39 else (1092 - z) % 39

private def point (z : ℕ) : ℕ :=
  if z % 4 = 1 then z % 39 else (1092 - z) % 39

private lemma point_lt (z : ℕ) : point z < 39 := by
  unfold point
  split <;> omega

-- Reflect the 1 mod 4 sites in 273. In each block of 78 sites
-- exactly one odd representative occurs for each residue mod 39.
private lemma census (w : ℕ → ℕ) :
    ∑ z ∈ (Icc 1 545).filter (fun z : ℕ => z % 2 = 1), w (slot z) =
      7 * ∑ z ∈ range 39, w z := by
  let D := (Icc 1 545).filter (fun z : ℕ => z % 2 = 1)
  let ρ (z : ℕ) := if z % 4 = 3 then z else 546 - z
  have hm : ∀ z ∈ D, ρ z ∈ D := by
    simp only [D, mem_filter, mem_Icc, ρ]
    intro z hz
    split <;> omega
  have hi : ∀ z ∈ D, ρ (ρ z) = z := by
    simp only [D, mem_filter, mem_Icc, ρ]
    intro z hz
    split_ifs <;> omega
  calc
    _ = ∑ z ∈ D, w (z % 39) := by
      refine sum_bij' (fun z _ => ρ z) (fun z _ => ρ z) hm hm hi hi ?_
      intro z hz
      have : z ≤ 545 := (mem_Icc.mp (mem_filter.mp hz).1).2
      apply congrArg w
      simp only [ρ, slot]
      split_ifs <;> omega
    _ = ∑ p ∈ range 7 ×ˢ range 39, w p.2 := by
      refine sum_bij (fun z _ => (z / 78, z % 39)) ?_ ?_ ?_ (fun _ _ => rfl)
      · simp only [D, mem_filter, mem_Icc, mem_product, mem_range]
        intro z hz
        omega
      · simp only [D, mem_filter, mem_Icc, Prod.mk.injEq]
        intro z hz t ht he
        omega
      · rintro ⟨i, j⟩ hp
        simp only [mem_product, mem_range] at hp
        refine ⟨78 * i + j + (if j % 2 = 0 then 39 else 0), ?_, ?_⟩
        · simp only [D, mem_filter, mem_Icc]
          split <;> omega
        · apply Prod.ext <;> dsimp <;> split <;> omega
    _ = _ := by rw [sum_product]; simp

private lemma single (z : ℕ) (hz : z ≤ 545) (ho : z % 2 = 1) :
    slot z = (39 - point z) % 39 := by
  unfold slot point
  split_ifs <;> omega

private lemma reflected (z : ℕ) (hz : z ≤ 545) (ho : z % 2 = 1) :
    slot (546 - z) = point z := by
  unfold slot point
  split_ifs <;> omega

-- The signs of x and y/2 decide which member of the pair comes first.
private lemma cross (w : ℕ → ℕ) (x y : ℕ) (hx : x ≤ 545) (hy : y ≤ 545)
    (hxo : x % 2 = 1) (hye : y % 4 = 2) :
    w (slot (x + y)) + w (slot (Nat.dist x y)) =
      w ((point x + 2 * point (y / 2)) % 39) +
        w ((point x + 78 - 2 * point (y / 2)) % 39) := by
  have hd : Nat.dist x y = if x ≤ y then y - x else x - y := by
    unfold Nat.dist
    split <;> omega
  rw [hd]
  by_cases h : x % 4 = (y / 2) % 4
  · congr 1 <;> apply congrArg w <;> unfold slot point <;>
      split_ifs <;> omega
  · rw [add_comm]
    congr 1 <;> apply congrArg w <;> unfold slot point <;>
      split_ifs <;> omega

theorem orient_odd (X Y : Finset ℕ)
    (hx : X.card = 19) (hy : Y.card = 6)
    (hX : X ⊆ Icc 1 545) (hY : Y ⊆ Icc 1 545)
    (hxo : ∀ x ∈ X, x % 2 = 1) (hye : ∀ y ∈ Y, y % 4 = 2)
    (h : ∀ f : ℕ → ℕ,
      (∑ z ∈ (Icc 1 545).filter (fun z : ℕ => z % 2 = 1), f z) =
        (∑ x ∈ X, (f x + f (546 - x) + ∑ y ∈ Y, (f (x + y) + f (Nat.dist x y)))) +
          f 273 + ∑ y ∈ Y, f (y / 2)) :
    ∃ a b : List ℕ, a.length = 19 ∧ b.length = 6 ∧
      (∀ x ∈ a, x < 39) ∧ (∀ y ∈ b, y < 39) ∧
      ∀ w : ℕ → ℕ, 7 * (∑ z ∈ range 39, w z) =
        w 0 + (b.map fun y => w ((39-y) % 39)).sum +
          (a.map fun x => w x + w ((39-x) % 39) +
            (b.map fun y => w ((x+2*y) % 39) + w ((x+78-2*y) % 39)).sum).sum := by
  refine ⟨X.toList.map point, Y.toList.map (fun y => point (y / 2)),
    by simp [hx], by simp [hy], ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact point_lt x
  · intro z hz
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
    exact point_lt (y / 2)
  intro w
  have hw := h (fun z => w (slot z))
  rw [census] at hw
  have h0 : slot 273 = 0 := rfl
  rw [hw, h0, add_assoc, add_comm]
  simp only [List.map_map, Function.comp_def, sum_map_toList]
  refine congrArg₂ Nat.add ?_ ?_
  · refine congrArg (w 0 + ·) ?_
    apply sum_congr rfl
    intro y hy'
    have h1 := (mem_Icc.mp (hY hy')).2
    have h2 := hye y hy'
    exact congrArg w (single (y / 2) (by omega) (by omega))
  · apply sum_congr rfl
    intro x hx'
    have h1 := (mem_Icc.mp (hX hx')).2
    rw [single x h1 (hxo x hx'), reflected x h1 (hxo x hx'), add_comm (w _)]
    refine congrArg (w (point x) + w ((39 - point x) % 39) + ·) ?_
    apply sum_congr rfl
    intro y hy'
    exact cross w x y h1 (mem_Icc.mp (hY hy')).2 (hxo x hx') (hye y hy')

end OddAudit
