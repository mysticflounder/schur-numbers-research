/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Conclusion
import ClassicalSchur.Upper26Finite.Certificate15
import ClassicalSchur.Upper26Finite.Certificate16

/-! Kernel-checked high and low site bounds for maximal 26-element classes. -/
namespace ClassicalSchur.Upper26Conclusion
open Finset

theorem high_at_most_fourteen (B : Finset ℕ)
    (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B) :
    (TerminalParity1779.highSites 546 B).card ≤ 14 := by
  apply high_at_most_fourteen_of_minima B hcard h546 hm
  · simpa using (le_of_eq Upper26Finite.minimum15.symm)
  · simpa [Upper26Finite.low16, Upper26Finite.high16] using
      (le_of_eq Upper26Finite.minimum16.symm)

theorem low_at_least_eleven (B : Finset ℕ)
    (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B) :
    11 ≤ (Upper26SetBridge.lowSites (B.erase 546)).card := by
  let A := B.erase 546
  have hA : A.card = 25 := by simp [A, card_erase_of_mem h546, hcard]
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 545 ∧ a ≠ 273 := by
    intro a ha
    obtain ⟨hne, hB⟩ := mem_erase.mp ha
    have hb := mem_Icc.mp (hm.1.1 hB)
    refine ⟨hb.1, by omega, ?_⟩
    intro e
    have hmid : 273 ∈ B := e ▸ hB
    exact hm.1.2 273 hmid 273 hmid (by simpa using h546)
  have hsum : ∀ a ∈ A, ∀ b ∈ A, a + b ≠ 546 := by
    intro a ha b hb eq
    exact hm.1.2 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 (eq ▸ h546)
  have heq : (A.filter fun a => 274 ≤ a) = TerminalParity1779.highSites 546 B := by
    ext a
    simp only [A, TerminalParity1779.highSites, mem_filter, mem_erase]
    constructor <;> rintro ⟨⟨ha, hb⟩, hc⟩ <;> exact ⟨⟨ha, hb⟩, by omega⟩
  have hhigh : (Upper26SetBridge.reflectedSites A).card ≤ 14 := by
    rw [Upper26SetBridge.reflectedSites_card A (fun a ha => (hmem a ha).2.1), heq]
    exact high_at_most_fourteen B hcard h546 hm
  obtain ⟨_, _, _, hcount⟩ := Upper26SetBridge.terminal_partition A hmem hsum
  change 11 ≤ (Upper26SetBridge.lowSites A).card
  omega

#print axioms high_at_most_fourteen
#print axioms low_at_least_eleven
end ClassicalSchur.Upper26Conclusion
