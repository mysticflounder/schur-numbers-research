/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Base
import ClassicalSchur.SiteBitTest

/-! Direct checks for the near-colouring in `research/rule90-546/intersection.md`.
Each bitmask lists the sites of one colour, with bit x representing site x. -/

namespace ClassicalSchur.Rule90

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem card_D : D.card = 375 := by decide +kernel

theorem card_D_erase {x : ℕ} (hx : x ∈ D) : (D.erase x).card = 374 := by
  rw [Finset.card_erase_of_mem hx, card_D]

private def masks : Fin 5 → ℕ :=
  ![0x1010102020002000004040400010101030202100000000000000000010100000000002020202000000008080808101010102024242400080808000000101010100404040,
    0x4040404050505070703030303020202000000000000000000000000000000000000000000000000202020202020282828080818181818141414141406060406020202020,
    0x1000200000000000004000000000100021000000000000000000001000000200000000020000801000010000000201400000004000000080010000000041010100,
    0x20a0208080000000000000000000000000001010111111111111111101010111111111111111111111110101000000004040000000020202020202828282828282828282,
    0x181018101018181818181818181c1c1c1c1c1c0c0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0606070707070703030303030303030303030301010301010101010]

private def removed (d : ℕ) (c : Fin 5) : ℕ :=
  masks c &&& (masks c ^^^ (1 <<< d))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem mask_checks :
    ∀ d ∈ ({8,16} : Finset ℕ),
      (∀ c : Fin 5, IndependentSites.sumFreeBits (removed d c) 544 = true) ∧
      (∀ x : Fin 545, 1 ≤ x.val →
        (x.val % 8 = 0 ∨ 4 ≤ x.val % 8 ∨ (x.val % 8 = 1 ∧ x.val ≤ 280)) →
        x.val ≠ d → (removed d (near x.val)).testBit x.val = true) := by
  decide +kernel

/-- Either deletion makes the displayed word a proper colouring. -/
theorem near_erase : ∀ x ∈ ({8,16} : Finset ℕ), Proper (D.erase x) near := by
  intro d hd
  obtain ⟨safe, covers⟩ := mask_checks d hd
  let L := fun x => if x ∈ D.erase d then ({near x} : Finset (Fin 5)) else ∅
  have allowed (x : ℕ) (hx : x ∈ D.erase d) : near x ∈ L x := by
    simp only [L, hx, ↓reduceIte, Finset.mem_singleton]
  have test := IndependentSites.bit_test (N := 544) L (removed d) (by
    intro i hi c hc
    by_cases h : i ∈ D.erase d
    · simp only [L, h, ↓reduceIte, Finset.mem_singleton] at hc
      subst c
      obtain ⟨hne, hD⟩ := Finset.mem_erase.mp h
      obtain ⟨lo, up, pattern⟩ := (mem_D i).mp hD
      exact covers ⟨i, by omega⟩ lo pattern hne
    · simp only [L, h, ↓reduceIte] at hc
      exact absurd hc (Finset.notMem_empty _)) safe
  intro x hx y hy hz hxy hxz
  have lo (i : ℕ) (hi : i ∈ D.erase d) := (mem_D i).mp (Finset.mem_erase.mp hi).2
  apply test x y (lo x hx).1 (lo y hy).1 (lo (x+y) hz).2.1 (near x) (allowed x hx)
  · rw [hxy]
    exact allowed y hy
  · rw [hxz]
    exact allowed (x+y) hz

/-- Both erased sites must occur in every offending triple. This leaves
exactly the two displayed sums when the summands are ordered. -/
theorem near_violations (x y : ℕ) :
    (x ≤ y ∧ x ∈ D ∧ y ∈ D ∧ x+y ∈ D ∧ near x = near y ∧ near x = near (x+y)) ↔
    (x = 8 ∧ y = 8) ∨ (x = 8 ∧ y = 16) := by
  constructor
  · rintro ⟨hle, hx, hy, hz, hxy, hxz⟩
    have hit (d : ℕ) (hd : d ∈ ({8,16} : Finset ℕ)) : x = d ∨ y = d ∨ x+y = d := by
      by_contra! h
      exact near_erase d hd x (Finset.mem_erase.mpr ⟨h.1, hx⟩)
        y (Finset.mem_erase.mpr ⟨h.2.1, hy⟩) (Finset.mem_erase.mpr ⟨h.2.2, hz⟩) hxy hxz
    have h8 := hit 8 (by decide)
    have h16 := hit 16 (by decide)
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [mem_D] <;> decide +kernel

end ClassicalSchur.Rule90
