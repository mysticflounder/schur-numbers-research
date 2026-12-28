/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90SecondTree
import ClassicalSchur.SiteBitTest

/-! The second near-colouring, recorded in `research/rule90-546/near-24140.txt`. -/

namespace ClassicalSchur.Rule90

/-- Bits indexed by site, in increasing colour order. -/
private def secondMasks : Fin 5 → ℕ :=
  ![0x1810000010080010100010181800101818101c081a0e0a0c0a0a0e00060a0e080a0a0c0a0e0a080a0e0604020704050503030001030100030101020101010301010103010,
    0x1010303021210000004040400090901030202020000000004000009090000020000022020242404000909090802121210342424240001000808080000101010340424000,
    0x202000000000000000000000404040404050105051115111115111410151115151511151111111111101010100000000000020200022220222020282a28282a082a082a2,
    0x40c1c040d010d0f0f0b03020302020200000000000000000000000000000000000000000000002020202020202028280808081818181c141414151604060400000000000,
    0x18000402000010080100100000000800100000000200000002000000000000200000000200000002040019000024001100002400080002000010000004021010140]

private def withoutSite (d : ℕ) (c : Fin 5) : ℕ :=
  secondMasks c &&& (secondMasks c ^^^ (1 <<< d))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem second_checks :
    ∀ d ∈ ({8,16} : Finset ℕ),
      (∀ c : Fin 5, IndependentSites.sumFreeBits (withoutSite d c) 544 = true) ∧
      (∀ x : Fin 545, 1 ≤ x.val →
        (x.val % 8 = 0 ∨ 4 ≤ x.val % 8 ∨ (x.val % 8 = 1 ∧ x.val ≤ 280)) →
        x.val ≠ d → (withoutSite d (second x.val)).testBit x.val = true) := by
  decide +kernel

/-- Either deletion makes the second word proper on the remaining sites. -/
theorem second_erase : ∀ x ∈ ({8,16} : Finset ℕ), Proper (D.erase x) second := by
  intro d hd
  obtain ⟨safe, covers⟩ := second_checks d hd
  let L : ℕ → Finset (Fin 5) := fun x => Finset.univ.filter (fun c => (withoutSite d c).testBit x = true)
  have test := IndependentSites.bit_test (N := 544) L (withoutSite d)
    (fun _ _ _ hc => (Finset.mem_filter.mp hc).2) safe
  have allowed (x : ℕ) (hx : x ∈ D.erase d) : second x ∈ L x := by
    obtain ⟨hne, hD⟩ := Finset.mem_erase.mp hx
    obtain ⟨lo, up, pattern⟩ := (mem_D x).mp hD
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, covers ⟨x, by omega⟩ lo pattern hne⟩
  intro x hx y hy hz hxy hxz
  have lo (i : ℕ) (hi : i ∈ D.erase d) := (mem_D i).mp (Finset.mem_erase.mp hi).2
  apply test x y (lo x hx).1 (lo y hy).1 (lo (x+y) hz).2.1 (second x) (allowed x hx)
  · rw [hxy]
    exact allowed y hy
  · rw [hxz]
    exact allowed (x+y) hz

/-- Both erased sites must occur in every offending triple. This leaves
exactly the two displayed sums when the summands are ordered. -/
theorem second_violations (x y : ℕ) :
    (x ≤ y ∧ x ∈ D ∧ y ∈ D ∧ x+y ∈ D ∧ second x = second y ∧ second x = second (x+y)) ↔
    (x = 8 ∧ y = 8) ∨ (x = 8 ∧ y = 16) := by
  constructor
  · rintro ⟨hle, hx, hy, hz, hxy, hxz⟩
    have hit (d : ℕ) (hd : d ∈ ({8,16} : Finset ℕ)) : x = d ∨ y = d ∨ x+y = d := by
      by_contra! h
      exact second_erase d hd x (Finset.mem_erase.mpr ⟨h.1, hx⟩)
        y (Finset.mem_erase.mpr ⟨h.2.1, hy⟩) (Finset.mem_erase.mpr ⟨h.2.2, hz⟩) hxy hxz
    have h8 := hit 8 (by decide)
    have h16 := hit 16 (by decide)
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [mem_D] <;> decide +kernel

end ClassicalSchur.Rule90
