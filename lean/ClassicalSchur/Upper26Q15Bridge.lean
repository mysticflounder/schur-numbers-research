/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26SetBridge
import ClassicalSchur.Upper26Cut15

namespace ClassicalSchur.Upper26SetBridge
open Finset BigOperators

theorem minimum15_le_charges (L H : Finset ℕ)
    (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 272)
    (hH : ∀ x ∈ H, 1 ≤ x ∧ x ≤ 272)
    (hdis : Disjoint L H) (hp : L.card = 10) (hq : H.card = 15) :
    Upper26Finite.minimum 10 15 80 255 11761860 Upper26Finite.low15 Upper26Finite.high15 ≤
      255 * (siteCharge L H hp hq 80 + Upper26Cuts.pairLoss
        (fun i => (L.orderEmbOfFin hp i : ℤ))
        (fun j => (H.orderEmbOfFin hq j : ℤ))) := by
  have hdp := minimum15_le_sets L H hL hH hdis hp hq
  rw [setCost_split L H _ _ hL hH hdis hp hq] at hdp
  have hcut := Upper26Cut15.bound
    (fun i => (L.orderEmbOfFin hp i : ℤ)) (fun j => (H.orderEmbOfFin hq j : ℤ))
  rw [Upper26Cuts.evalCoeff_expanded] at hcut
  simp only [Upper26Cut15.expected] at hcut
  change 11761860 +
      (∑ i : Fin 10, Upper26Finite.low15[i.val]! * (L.orderEmbOfFin hp i : ℤ)) +
      (∑ j : Fin 15, Upper26Finite.high15[j.val]! * (H.orderEmbOfFin hq j : ℤ)) ≤ _ at hcut
  omega

theorem minimum15_le_maximal (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B)
    (hhigh : (TerminalParity1779.highSites 546 B).card = 15) :
    let A := B.erase 546
    let L := lowSites A
    let H := reflectedSites A
    ∃ hp : L.card = 10, ∃ hq : H.card = 15,
      Upper26Finite.minimum 10 15 80 255 11761860 Upper26Finite.low15 Upper26Finite.high15 ≤
        255 * (siteCharge L H hp hq 80 + Upper26Cuts.pairLoss
          (fun i => (L.orderEmbOfFin hp i : ℤ))
          (fun j => (H.orderEmbOfFin hq j : ℤ))) := by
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
  have hq : (reflectedSites A).card = 15 := by
    rw [reflectedSites_card A (fun a ha => (hmem a ha).2.1), heq, hhigh]
  obtain ⟨hL, hH, hdis, hcount⟩ := terminal_partition A hmem hsum
  have hp : (lowSites A).card = 10 := by omega
  exact ⟨hp, hq, minimum15_le_charges (lowSites A) (reflectedSites A) hL hH hdis hp hq⟩

end ClassicalSchur.Upper26SetBridge
