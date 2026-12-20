/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib
import ClassicalSchur.MixedPairCore
import ClassicalSchur.TerminalSaturation546

/-!
# Individually admissible insertions at 546

The coverage and pair-conflict arguments of
`research/obstruction-closure-matrix/two-insertions.md` do not require a
cardinality hypothesis on the starting set.
-/

namespace ClassicalSchur.TerminalInsert546

open Finset

def SF (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A

/-- A new forbidden triple either sums to the new site or uses it as
one or both summands. -/
theorem insertion_obstruction {A : Finset ℕ} (hA : ∀ x ∈ A, 1 ≤ x)
    (hf : SF A) {z : ℕ} (hz : 1 ≤ z) (hi : ¬ SF (insert z A)) :
    (∃ a ∈ A, ∃ b ∈ A, a + b = z) ∨
    (∃ a ∈ A, ∃ b ∈ A, a + z = b) ∨ 2 * z ∈ A := by
  unfold SF at hi
  push Not at hi
  obtain ⟨x, hx, y, hy, hxy⟩ := hi
  rcases mem_insert.mp hxy with hs | hs
  · have hpos : ∀ t ∈ insert z A, 1 ≤ t := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact hz
      · exact hA t ht
    have hxpos := hpos x hx
    have hypos := hpos y hy
    exact Or.inl ⟨x, (mem_insert.mp hx).resolve_left (by omega),
      y, (mem_insert.mp hy).resolve_left (by omega), hs⟩
  · right
    rcases mem_insert.mp hx with rfl | hxA <;> rcases mem_insert.mp hy with rfl | hyA
    · exact Or.inr (by rwa [two_mul])
    · exact Or.inl ⟨y, hyA, _, hs, Nat.add_comm _ _⟩
    · exact Or.inl ⟨x, hxA, _, hs, rfl⟩
    · exact (hf x hxA y hyA hs).elim

open scoped Classical in
/-- Sites outside `B` that can be inserted individually. -/
noncomputable def free (B : Finset ℕ) : Finset ℕ :=
  (Icc 1 546).filter fun z => z ∉ B ∧ SF (insert z B)

theorem mem_free {B : Finset ℕ} {x : ℕ} :
    x ∈ free B ↔ x ∈ Icc 1 546 ∧ x ∉ B ∧ SF (insert x B) := by
  classical
  rw [free, mem_filter]

/-- An uncovered site can be added to the set. -/
theorem coverage (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (hs : SF B) :
    ∀ z : ℕ, 1 ≤ z → z ≤ 546 →
      z ∈ free B ∨ z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B := by
  intro z hz hz'
  by_cases hb : z ∈ B
  · exact Or.inr (Or.inl hb)
  by_cases hi : SF (insert z B)
  · exact Or.inl (mem_free.mpr ⟨mem_Icc.mpr ⟨hz, hz'⟩, hb, hi⟩)
  exact Or.inr (Or.inr (insertion_obstruction
    (fun x hx => (hB x hx).1) hs hz hi))

theorem bounds (B : Finset ℕ) (ht : 546 ∈ B) :
    ∀ x ∈ free B, 1 ≤ x ∧ x ≤ 546 ∧ x ≠ 273 := by
  intro x hx
  obtain ⟨hxI, _, hsf⟩ := mem_free.mp hx
  obtain ⟨hl, hu⟩ := mem_Icc.mp hxI
  refine ⟨hl, hu, ?_⟩
  rintro rfl
  exact hsf 273 (mem_insert_self _ _) 273 (mem_insert_self _ _) (mem_insert_of_mem ht)

/-- If two individually admissible sites conflict, the forbidden triple
uses both of them. The smaller one can occur twice. -/
theorem conflict (B : Finset ℕ)
    (hp : ¬ ∃ x ∈ free B, ∃ y ∈ free B, x < y ∧ SF (insert x (insert y B))) :
    ∀ x ∈ free B, ∀ y ∈ free B, x < y →
      y = 2 * x ∨ y - x ∈ B ∨ y + x ∈ B := by
  intro x hx y hy hxy
  have hxpos := (mem_Icc.mp (mem_free.mp hx).1).1
  have sx := (mem_free.mp hx).2.2
  have sy := (mem_free.mp hy).2.2
  have hpos (t : ℕ) (ht : t ∈ insert y B) : 1 ≤ t := by
    have hn : t ≠ 0 := by
      rintro rfl
      exact sy 0 ht 0 ht ht
    omega
  have hfail : ¬ SF (insert x (insert y B)) :=
    fun h => hp ⟨x, hx, y, hy, hxy, h⟩
  rcases insertion_obstruction hpos sy hxpos hfail with
    ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩ | hd
  · have haB := (mem_insert.mp ha).resolve_left (by omega)
    have hbB := (mem_insert.mp hb).resolve_left (by omega)
    exact (sx a (mem_insert_of_mem haB) b (mem_insert_of_mem hbB)
      (by rw [he]; exact mem_insert_self _ _)).elim
  · rcases mem_insert.mp ha with rfl | haB
    · exact Or.inr (Or.inr (by rw [he]; exact (mem_insert.mp hb).resolve_left (by omega)))
    rcases mem_insert.mp hb with rfl | hbB
    · exact Or.inr (Or.inl (by rwa [show b - x = a by omega]))
    exact (sx a (mem_insert_of_mem haB) x (mem_insert_self _ _)
      (by rw [he]; exact mem_insert_of_mem hbB)).elim
  · rcases mem_insert.mp hd with he | hdB
    · exact Or.inl he.symm
    rw [two_mul] at hdB
    exact (sx x (mem_insert_self _ _) x (mem_insert_self _ _) (mem_insert_of_mem hdB)).elim

end ClassicalSchur.TerminalInsert546
