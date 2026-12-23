/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Multiplicity of path covers

A path with an ordering of its n vertices has one edge between each consecutive
pair. Counting its covers by size gives the multiplicity of the cheapest
repairs when each deleted vertex costs one. The vertices here are indices in
the ordering. Transporting an ordering from a particular residual graph is a
separate step.
-/

namespace ClassicalSchur

open Finset

/-- All size-k covers of the path on the vertices 0 through n−1. -/
noncomputable def pathCovers (n k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((range n).powersetCard k).filter fun s =>
    ∀ i : ℕ, i + 1 < n → i ∈ s ∨ i + 1 ∈ s

theorem mem_pathCovers {n k : ℕ} {s : Finset ℕ} :
    s ∈ pathCovers n k ↔ s ⊆ range n ∧ s.card = k ∧
      ∀ i : ℕ, i + 1 < n → i ∈ s ∨ i + 1 ∈ s := by
  classical
  simp only [pathCovers, mem_filter, mem_powersetCard, and_assoc]

/-- Removing a selected last vertex leaves an arbitrary cover of the shorter path. -/
private theorem card_pathCovers_last (n k : ℕ) :
    ((pathCovers (n + 1) (k + 1)).filter fun s => n ∈ s).card =
      (pathCovers n k).card := by
  refine card_bij' (fun s _ => s.erase n) (fun s _ => insert n s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h, hn⟩ := mem_filter.mp hs
    obtain ⟨sub, sz, cover⟩ := mem_pathCovers.mp h
    refine mem_pathCovers.mpr ⟨?_, by rw [card_erase_of_mem hn, sz]; rfl, ?_⟩
    · intro a ha
      obtain ⟨hne, ha⟩ := mem_erase.mp ha
      have := mem_range.mp (sub ha)
      exact mem_range.mpr (by omega)
    · intro i hi
      rcases cover i (by omega) with h | h
      · exact Or.inl (mem_erase.mpr ⟨by omega, h⟩)
      · exact Or.inr (mem_erase.mpr ⟨by omega, h⟩)
  · intro s hs
    obtain ⟨sub, sz, cover⟩ := mem_pathCovers.mp hs
    have hn : n ∉ s := fun h => (Nat.lt_irrefl n) (mem_range.mp (sub h))
    refine mem_filter.mpr ⟨mem_pathCovers.mpr ⟨?_, by rw [card_insert_of_notMem hn, sz], ?_⟩,
      mem_insert_self ..⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | h
      · exact mem_range.mpr (by omega)
      · exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (sub h)))
    · intro i hi
      by_cases heq : i + 1 = n
      · exact Or.inr (mem_insert.mpr (Or.inl heq))
      · exact (cover i (by omega)).imp (mem_insert_of_mem) (mem_insert_of_mem)
  · intro s hs
    exact insert_erase (mem_filter.mp hs).2
  · intro s hs
    exact erase_insert (fun h => (Nat.lt_irrefl n) (mem_range.mp ((mem_pathCovers.mp hs).1 h)))

/-- Omitting the last vertex forces its predecessor. -/
private theorem pathCovers_without_last (n k : ℕ) :
    ((pathCovers (n + 2) k).filter fun s => n + 1 ∉ s) =
      ((pathCovers (n + 1) k).filter fun s => n ∈ s) := by
  ext s
  simp only [mem_filter, mem_pathCovers]
  constructor
  · rintro ⟨⟨sub, sz, cover⟩, hn⟩
    refine ⟨⟨?_, sz, fun i hi => cover i (by omega)⟩, (cover n (by omega)).resolve_right hn⟩
    intro a ha
    have := mem_range.mp (sub ha)
    have hne : a ≠ n + 1 := by rintro rfl; contradiction
    exact mem_range.mpr (by omega)
  · rintro ⟨⟨sub, sz, cover⟩, hn⟩
    refine ⟨⟨fun a ha => mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (sub ha))), sz, ?_⟩,
      fun h => (Nat.lt_irrefl _) (mem_range.mp (sub h))⟩
    intro i hi
    by_cases heq : i = n
    · exact Or.inl (heq.symm ▸ hn)
    · exact cover i (by omega)

theorem card_pathCovers_recurrence (n k : ℕ) :
    (pathCovers (n + 2) (k + 1)).card =
      (pathCovers (n + 1) k).card + (pathCovers n k).card := by
  rw [← card_filter_add_card_filter_not (s := pathCovers (n + 2) (k + 1))
    (fun s => n + 1 ∈ s), pathCovers_without_last, card_pathCovers_last, card_pathCovers_last]

private theorem card_pathCovers_full (n : ℕ) : (pathCovers n n).card = 1 := by
  classical
  have full : (range n).powersetCard n = {range n} := by
    simpa using powersetCard_self (range n)
  have h : ∀ i : ℕ, i + 1 < n → i ∈ range n ∨ i + 1 ∈ range n :=
    fun _ hi => Or.inr (mem_range.mpr hi)
  simp only [pathCovers, full, filter_singleton, ite_eq_left h, card_singleton]

/-- Counting by the number of omissions also counts nonadjacent subsets of size n−k. -/
theorem card_pathCovers {n k : ℕ} (hk : k ≤ n) :
    (pathCovers n k).card = (k + 1).choose (n - k) := by
  induction k generalizing n with
  | zero =>
    obtain _ | _ | n := n
    · exact card_pathCovers_full 0
    · simp [pathCovers, powersetCard_zero]
    · have h : ¬ (∀ i : ℕ, i + 1 < n + 2 → i ∈ (∅ : Finset ℕ) ∨ i + 1 ∈ (∅ : Finset ℕ)) := by
        intro he
        simpa using he 0 (by omega)
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [pathCovers, powersetCard_zero, filter_singleton, ite_eq_right h, card_empty]
  | succ k ih =>
    by_cases h : n = k + 1
    · subst n
      rw [card_pathCovers_full, Nat.sub_self, Nat.choose_zero_right]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [card_pathCovers_recurrence, ih (by omega), ih (by omega),
      show m + 2 - (k + 1) = m - k + 1 by omega,
      show m + 1 - k = m - k + 1 by omega, Nat.choose_succ_succ (k + 1) (m - k), Nat.add_comm]

theorem card_pathCovers_even (m : ℕ) : (pathCovers (2 * m) m).card = m + 1 := by
  rw [card_pathCovers (by omega), show 2 * m - m = m by omega, Nat.choose_succ_self_right]

theorem card_pathCovers_odd (m : ℕ) : (pathCovers (2 * m + 1) m).card = 1 := by
  rw [card_pathCovers (by omega), show 2 * m + 1 - m = m + 1 by omega, Nat.choose_self]

/-- An odd path has a unique minimum cover. An even path has one more
minimum cover than its minimum cover size. This includes the empty path. -/
theorem card_pathCovers_minimum (n : ℕ) :
    (pathCovers n (n / 2)).card = if n % 2 = 0 then n / 2 + 1 else 1 := by
  split
  · conv_lhs => arg 1; arg 1; rw [show n = 2 * (n / 2) by omega]
    exact card_pathCovers_even _
  · conv_lhs => arg 1; arg 1; rw [show n = 2 * (n / 2) + 1 by omega]
    exact card_pathCovers_odd _

theorem pathCovers_minimum {n k : ℕ} (h : (pathCovers n k).Nonempty) : n / 2 ≤ k := by
  by_contra! hlt
  have := card_pos.mpr h
  rw [card_pathCovers (by omega), Nat.choose_eq_zero_of_lt (by omega)] at this
  omega

end ClassicalSchur
