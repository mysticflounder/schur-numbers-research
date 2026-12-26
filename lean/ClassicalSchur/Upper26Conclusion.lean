/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26PairBridge
import ClassicalSchur.Upper26Q15Bridge
import ClassicalSchur.Upper26Exception

/-! # Conditional size-26 terminal exclusions

This connects the weighted cover, pair-loss decomposition and dynamic
program. The remaining hypothesis is the finite minimum to be kernel-checked.
-/
namespace ClassicalSchur.Upper26Conclusion
open Finset TerminalTokens546 Upper26Loss

/-- A 16-high-site class is impossible when the finite dynamic-program
minimum is at least 107723. -/
theorem no_sixteen_of_minimum (B : Finset ℕ)
    (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B)
    (hhigh : (TerminalParity1779.highSites 546 B).card = 16)
    (hminimum : 107723 ≤ Upper26Finite.minimum 9 16 0 2 92646 Upper26Finite.low16 Upper26Finite.high16)
 : False := by
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun x hx => mem_Icc.mp (hm.1.1 hx)
  have h273 : 273 ∉ B := fun h => hm.1.2 273 h 273 h (by simpa using h546)
  have hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B := by
    intro z hl hu
    refine (TerminalInsert546.coverage B hB hm.1.2 z hl hu).resolve_left ?_
    intro hz
    obtain ⟨hi, hn, hs⟩ := TerminalInsert546.mem_free.mp hz
    have sub : insert z B ⊆ B := hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B)
    exact hn (sub (mem_insert_self _ _))
  have hmem : ∀ x ∈ B.erase 546, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273 := by
    intro x hx
    obtain ⟨hne, hb⟩ := mem_erase.mp hx
    have h := hB x hb
    exact ⟨h.1, by omega, fun e => h273 (e ▸ hb)⟩
  have hsum : ∀ a ∈ B.erase 546, ∀ b ∈ B.erase 546, a + b ≠ 546 := by
    intro a ha b hb e
    exact hm.1.2 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 (e ▸ h546)
  have hhigh' : ((B.erase 546).filter fun x => 274 ≤ x).card = 16 := by
    have heq : ((B.erase 546).filter fun x => 274 ≤ x) = TerminalParity1779.highSites 546 B := by
      ext x
      simp only [TerminalParity1779.highSites, mem_filter, mem_erase]
      constructor <;> rintro ⟨⟨ha, hb⟩, hc⟩ <;> exact ⟨⟨ha, hb⟩, by omega⟩
    rw [heq]
    exact hhigh
  obtain ⟨hp, hq, hbound⟩ := Upper26SetBridge.minimum16_le_maximal B hcard h546 hm hhigh
  have hpair := Upper26SetBridge.pairLoss_eq_deficits (B.erase 546) hmem hp hq
  have hpair' : Upper26Cuts.pairLoss
      (fun i => (Upper26SetBridge.lowSites (B.erase 546)).orderEmbOfFin hp i)
      (fun j => (Upper26SetBridge.reflectedSites (B.erase 546)).orderEmbOfFin hq j) ≤
      ((∑ x ∈ (B.erase 546).filter (fun x => x < 273), deficit (2*x)) +
        (∑ r ∈ ltPairs (B.erase 546), pairDeficit r) : ℕ) := by
    push_cast
    exact le_of_eq hpair
  have hbudget := site_budget_16 B hcard h546 hB h273 hcover hmem hsum hhigh' hp hq _ hpair'
  omega


/-- A 15-high-site class is impossible when the finite dynamic-program
minimum is at least 14277931. -/
theorem no_fifteen_of_minimum (B : Finset ℕ)
    (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B)
    (hhigh : (TerminalParity1779.highSites 546 B).card = 15)
    (hminimum : 14277931 ≤ Upper26Finite.minimum 10 15 80 255 11761860 Upper26Finite.low15 Upper26Finite.high15)
 : False := by
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun x hx => mem_Icc.mp (hm.1.1 hx)
  have h273 : 273 ∉ B := fun h => hm.1.2 273 h 273 h (by simpa using h546)
  have hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B := by
    intro z hl hu
    refine (TerminalInsert546.coverage B hB hm.1.2 z hl hu).resolve_left ?_
    intro hz
    obtain ⟨hi, hn, hs⟩ := TerminalInsert546.mem_free.mp hz
    have sub : insert z B ⊆ B := hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B)
    exact hn (sub (mem_insert_self _ _))
  have hmem : ∀ x ∈ B.erase 546, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273 := by
    intro x hx
    obtain ⟨hne, hb⟩ := mem_erase.mp hx
    have h := hB x hb
    exact ⟨h.1, by omega, fun e => h273 (e ▸ hb)⟩
  have hsum : ∀ a ∈ B.erase 546, ∀ b ∈ B.erase 546, a + b ≠ 546 := by
    intro a ha b hb e
    exact hm.1.2 a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 (e ▸ h546)
  have hhigh' : ((B.erase 546).filter fun x => 274 ≤ x).card = 15 := by
    have heq : ((B.erase 546).filter fun x => 274 ≤ x) = TerminalParity1779.highSites 546 B := by
      ext x
      simp only [TerminalParity1779.highSites, mem_filter, mem_erase]
      constructor <;> rintro ⟨⟨ha, hb⟩, hc⟩ <;> exact ⟨⟨ha, hb⟩, by omega⟩
    rw [heq]
    exact hhigh
  obtain ⟨hp, hq, hbound⟩ := Upper26SetBridge.minimum15_le_maximal B hcard h546 hm hhigh
  have hpair := Upper26SetBridge.pairLoss_eq_deficits (B.erase 546) hmem hp hq
  have hpair' : Upper26Cuts.pairLoss
      (fun i => (Upper26SetBridge.lowSites (B.erase 546)).orderEmbOfFin hp i)
      (fun j => (Upper26SetBridge.reflectedSites (B.erase 546)).orderEmbOfFin hq j) ≤
      ((∑ x ∈ (B.erase 546).filter (fun x => x < 273), deficit (2*x)) +
        (∑ r ∈ ltPairs (B.erase 546), pairDeficit r) : ℕ) := by
    push_cast
    exact le_of_eq hpair
  have hodd := Upper26Parity.eight_odd_of_fifteen_high hcard h546 hm hhigh
  have hbudget := site_budget_15 B hcard h546 hB h273 hcover hmem hsum hhigh' hodd hp hq _ hpair'
  omega



/-- The two checked minimum bounds imply at most fourteen high sites. -/
theorem high_at_most_fourteen_of_minima (B : Finset ℕ)
    (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B)
    (hmin15 : 14277931 ≤ Upper26Finite.minimum 10 15 80 255 11761860 Upper26Finite.low15 Upper26Finite.high15)
    (hmin16 : 107723 ≤ Upper26Finite.minimum 9 16 0 2 92646 Upper26Finite.low16 Upper26Finite.high16) :
    (TerminalParity1779.highSites 546 B).card ≤ 14 := by
  have hle := Upper26High.high_at_most_sixteen hcard h546 hm
  by_contra hn
  have hs : (TerminalParity1779.highSites 546 B).card = 15 ∨
      (TerminalParity1779.highSites 546 B).card = 16 := by omega
  rcases hs with h15 | h16
  · exact no_fifteen_of_minimum B hcard h546 hm h15 hmin15
  · exact no_sixteen_of_minimum B hcard h546 hm h16 hmin16

end ClassicalSchur.Upper26Conclusion
