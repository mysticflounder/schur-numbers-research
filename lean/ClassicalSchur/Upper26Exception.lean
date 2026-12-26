/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26HighCoverage

/-!
# The fifteen-high parity exception

Combine the odd-site and even-high-site cover bounds.
-/

namespace ClassicalSchur.Upper26Parity
open Finset TerminalTokens546 TerminalInsert546 TerminalParity1779

/-- The seven-odd exception cannot occur when there are fifteen high sites. -/
theorem eight_odd_of_fifteen_high {B : Finset ℕ} (hcard : B.card = 26)
    (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B)
    (hhigh : (highSites 546 B).card = 15) :
    8 ≤ ∑ x ∈ B.erase 546, x % 2 := by
  let A := B.erase 546
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun x hx => mem_Icc.mp (hm.1.1 hx)
  have hmid : 273 ∉ B := fun hx => hm.1.2 273 hx 273 hx (by simpa using h546)
  have hA : A.card = 25 := by simp [A, hcard, h546]
  have hmem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273 := by
    intro x hx
    have ⟨hne, hxB⟩ := mem_erase.mp hx
    have hb := hB x hxB
    exact ⟨hb.1, by omega, fun he => hmid (he ▸ hxB)⟩
  have hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B := by
    intro z hl hu
    refine (TerminalInsert546.coverage B hB hm.1.2 z hl hu).resolve_left ?_
    intro hz
    obtain ⟨hi, hn, hs⟩ := TerminalInsert546.mem_free.mp hz
    have sub : insert z B ⊆ B := hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B)
    exact hn (sub (mem_insert_self _ _))
  have htokens := fun w => TerminalTokens546.cover w B hB hmid hcover
  have hH : (A.filter fun x => 273 < x).card = 15 := hhigh
  have hodd : 7 ≤ ∑ x ∈ A, x % 2 := odd_count_of_maximal hcard h546 hm
  change 8 ≤ ∑ x ∈ A, x % 2
  by_contra hn
  have heq : ∑ x ∈ A, x % 2 = 7 := by omega
  obtain ⟨heven, hodd', hHeven⟩ := seven_odd_fifteen_high_split hA hmem htokens heq hH
  have heqE : (A.filter (fun x => x < 273)).filter (fun x => x % 2 = 0) =
      B.filter (fun x => x < 273 ∧ x % 2 = 0) := by
    ext x
    simp only [A, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨⟨_, hb⟩, hl⟩, he⟩
      exact ⟨hb, hl, he⟩
    · rintro ⟨hb, hl, he⟩
      exact ⟨⟨⟨by omega, hb⟩, hl⟩, he⟩
  have heqO : (A.filter (fun x => x < 273)).filter (fun x => x % 2 = 1) =
      B.filter (fun x => x < 273 ∧ x % 2 = 1) := by
    ext x
    simp only [A, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨⟨_, hb⟩, hl⟩, he⟩
      exact ⟨hb, hl, he⟩
    · rintro ⟨hb, hl, he⟩
      exact ⟨⟨⟨by omega, hb⟩, hl⟩, he⟩
  rw [heqE] at heven
  rw [heqO] at hodd'
  exact Upper26HighCoverage.fifteen_even_high_impossible hcard h546 hm hhigh hHeven heven hodd'

end ClassicalSchur.Upper26Parity
