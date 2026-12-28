/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules

/-! Active reflected pairs for the 537-site question. -/

namespace ClassicalSchur.ActiveSlots537

/-- An active pair occupies both sites mirrored around 537. -/
def active (A : Set ℕ) (a : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ 268 ∧ a ∈ A ∧ 537 - a ∈ A

/-- The first-half representative of the pair containing twice the index. -/
def step (a : ℕ) : ℕ := min (2 * a) (537 - 2 * a)

theorem step_bounds {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 268) :
    1 ≤ step a ∧ step a ≤ 268 := by
  unfold step
  have h : 2*a ≤ 536 := by omega
  constructor
  · exact Nat.le_min.mpr ⟨by omega, by omega⟩
  · by_cases hh : 2*a ≤ 268
    · exact (Nat.min_le_left _ _).trans hh
    · exact (Nat.min_le_right _ _).trans (by omega)

/-- No active pair can be followed by an active pair under the doubling map. -/
theorem active_step_disjoint {A : Set ℕ} (hA : SumFree A) {a : ℕ}
    (ha : active A a) : ¬ active A (step a) := by
  intro hb
  obtain ⟨_, hbound, amem, _⟩ := ha
  obtain ⟨_, _, bmem, bmirror⟩ := hb
  have h2 : 2*a ≤ 536 := by omega
  have key : 2*a ∈ A := by
    unfold step at bmem bmirror
    by_cases hh : 2*a ≤ 537-2*a
    · simpa [min_eq_left hh] using bmem
    · have hh' : 537 - 2*a ≤ 2*a := by omega
      have he : 537 - (537 - 2*a) = 2*a := by omega
      simpa [min_eq_right hh', he] using bmirror
  exact hA a amem a amem (by simpa [two_mul] using key)

/-- The fixed pair cannot be active. -/
theorem fixed_not_active {A : Set ℕ} (hA : SumFree A) : ¬ active A 179 := by
  intro h
  obtain ⟨_, _, h179, h358⟩ := h
  exact hA 179 h179 179 h179 (by simpa using h358)

/-- Active pairs of the given colour. -/
def activeSlots {k : ℕ} (c : ℕ → Fin k) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 268).filter fun a => c a = i ∧ c (537 - a) = i

theorem mem_activeSlots {k : ℕ} (c : ℕ → Fin k) (i : Fin k) (a : ℕ) :
    a ∈ activeSlots c i ↔ active {x | c x = i} a := by
  simp [activeSlots, active, and_assoc]

/-- The active reflected pairs of a colour are its 537 blocker count. -/
theorem blockerCount_eq_active {k : ℕ} (c : ℕ → Fin k) (i : Fin k) :
    blockerCount c 537 i = (activeSlots c i).card := rfl

/-- The domain is encoded by zero-based indices. -/
def stepFin (i : Fin 268) : Fin 268 :=
  ⟨step (i.val+1) - 1, by have h := step_bounds (a := i.val+1) (by omega) (by omega); omega⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stepFin_iterate_89 : ∀ i : Fin 268, (stepFin^[89]) i = i := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stepFin_fixed : ∀ i : Fin 268, stepFin i = i ↔ i.val = 178 := by decide +kernel

/-- The 89th iterate being the identity makes the map a permutation. -/
theorem stepFin_injective : Function.Injective stepFin := by
  intro a b h
  have ha := stepFin_iterate_89 a
  have hb := stepFin_iterate_89 b
  have eq := congrArg (stepFin^[88]) h
  simpa [Function.iterate_succ_apply] using ha.symm.trans (eq.trans hb)

/-- The orbit of a site under the 537 doubling map. -/
def orbit (i : Fin 268) : Finset (Fin 268) :=
  (Finset.range 89).image (fun n => (stepFin^[n]) i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cycle_sizes : (orbit 0).card = 89 ∧ (orbit 2).card = 89 ∧
    (orbit 4).card = 89 ∧ (orbit 178).card = 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cycle_partition :
    Disjoint (orbit 0) (orbit 2) ∧ Disjoint (orbit 0) (orbit 4) ∧
    Disjoint (orbit 2) (orbit 4) ∧
    orbit 0 ∪ orbit 2 ∪ orbit 4 ∪ orbit 178 = Finset.univ := by decide +kernel

end ClassicalSchur.ActiveSlots537

namespace ClassicalSchur.MinedSubcell

/-- First-use form, using zero-based colour labels. -/
def FirstUse {k : ℕ} (c : ℕ → Fin k) (N : ℕ) : Prop :=
  ∀ i < N, (c (i + 1) : ℕ) ≤ (Finset.range i).sup fun x => (c (x + 1) : ℕ) + 1

/-- The 123321 case with first appearances τ and u of colours five and six. -/
def Subcell (N τ u : ℕ) (c : ℕ → Fin 6) : Prop :=
  SchurColoring N c ∧ FirstUse c N ∧ 6 < τ ∧ τ < u ∧ u ≤ N ∧
  c 1 = 0 ∧ c 2 = 1 ∧ c 3 = 2 ∧ c 4 = 2 ∧ c 5 = 1 ∧ c 6 = 0 ∧
  c τ = 4 ∧ (∀ i, 1 ≤ i → i < τ → c i ≠ 4) ∧
  c u = 5 ∧ (∀ i, 1 ≤ i → i < u → c i ≠ 5)

/-- A subcell persists when restricted after the first appearance of colour six. -/
theorem subcell_mono {N N' τ u : ℕ} {c : ℕ → Fin 6}
    (h : Subcell N τ u c) (hu : u ≤ N') (hN : N' ≤ N) : Subcell N' τ u c := by
  rcases h with ⟨hc, hf, ht, htu, _, hrest⟩
  exact ⟨hc.mono hN, fun i hi => hf i (hi.trans_le hN), ht, htu, hu, hrest⟩

/-- An empty subcell at a smaller endpoint remains empty at a larger one. -/
theorem subcell_empty_mono {N N' τ u : ℕ} (hu : u ≤ N') (hN : N' ≤ N)
    (empty : ∀ c, ¬ Subcell N' τ u c) : ∀ c, ¬ Subcell N τ u c := by
  intro c hc
  exact empty c (subcell_mono hc hu hN)

end ClassicalSchur.MinedSubcell
