/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalTwo546

/-!
# A second terminal site above the midpoint

Suppose all members below 546 lie in [1,272]. Covering 546 − x then requires
either x itself or two low members summing to 546 − x. The first two values
of x force 1 and 272. For odd x, an odd summand a would make 272 − a a
smaller positive odd number, so induction and sum-freeness force x itself.
-/

namespace ClassicalSchur.TerminalHigh546

open Finset TerminalInsert546 TerminalSaturation546 TerminalClosure546

/-- Coverage just on [274,545] already forces a member in this interval. -/
theorem high_of_covered (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (ht : 546 ∈ B) (hs : SF B)
    (hc : ∀ z : ℕ, 274 ≤ z → z ≤ 545 →
      z ∈ B ∨ (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) :
    ∃ z ∈ Icc 274 545, z ∈ B := by
  by_contra h
  have low (a : ℕ) (ha : a ∈ B) (hlt : a < 546) : a ≤ 272 := by
    have hmid : a ≠ 273 := by
      rintro rfl
      exact hs 273 ha 273 ha ht
    by_contra hn
    exact h ⟨a, mem_Icc.mpr (by omega), ha⟩
  have reflect (x : ℕ) (hx : 1 ≤ x) (hu : x ≤ 272) :
      x ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, a ≤ 272 ∧ b ≤ 272 ∧ a + b = 546 - x := by
    rcases hc (546 - x) (by omega) (by omega) with
      hz | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩ | hd
    · exact (h ⟨_, mem_Icc.mpr (by omega), hz⟩).elim
    · exact Or.inr ⟨a, ha, b, hb, low a ha (by omega), low b hb (by omega), he⟩
    · have hb' : b = 546 := by
        have := hB b hb
        by_contra hn
        have := low b hb (by omega)
        omega
      exact Or.inl (by rwa [show x = a by omega])
    · have := hB _ hd
      omega
  have h1 : 1 ∈ B := by
    rcases reflect 1 (by decide) (by decide) with h1 | ⟨a, _, b, _, ha, hb, he⟩
    · exact h1
    · omega
  have h272 : 272 ∈ B := by
    obtain ⟨a, ha, b, _, ha', hb', he⟩ :=
      (reflect 2 (by decide) (by decide)).resolve_left (hs 1 h1 1 h1)
    rwa [show 272 = a by omega]
  have odds (x : ℕ) (hu : x ≤ 272) (ho : x % 2 = 1) : x ∈ B := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      rcases reflect x (by omega) hu with hx | ⟨a, ha, b, hb, ha', hb', he⟩
      · exact hx
      have even (c : ℕ) (hc : c ∈ B) (hl : 274 - x ≤ c) (hu : c ≤ 272) :
          c % 2 = 0 := by
        by_contra hn
        have hm := ih (272 - c) (by omega) (by omega) (by omega)
        exact hs c hc _ hm (by rwa [show c + (272 - c) = 272 by omega])
      have := even a ha (by omega) ha'
      have := even b hb (by omega) hb'
      omega
  exact hs 1 h1 271 (odds 271 (by decide) (by decide)) h272

/-- A terminal set either meets [274,545] or admits an insertion there. -/
theorem high_or_free (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (ht : 546 ∈ B) (hs : SF B) :
    ∃ z ∈ Icc 274 545, z ∈ B ∨ z ∈ free B := by
  by_cases hf : ∃ z ∈ Icc 274 545, z ∈ free B
  · obtain ⟨z, hz, hf⟩ := hf
    exact ⟨z, hz, Or.inr hf⟩
  obtain ⟨z, hz, hm⟩ := high_of_covered B hB ht hs fun z hl hu =>
    (coverage B hB hs z (by omega) (by omega)).resolve_left
      (fun h => hf ⟨z, mem_Icc.mpr ⟨hl, hu⟩, h⟩)
  exact ⟨z, hz, Or.inl hm⟩

/-- Every inclusion-maximal sum-free subset containing 546 has another high site. -/
theorem high_of_maximal {B : Finset ℕ} (ht : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    ∃ z ∈ Icc 274 545, z ∈ B := by
  obtain ⟨z, hz, hb | hf⟩ := high_or_free B (fun _ h => mem_Icc.mp (hm.1.1 h)) ht hm.1.2
  · exact ⟨z, hz, hb⟩
  obtain ⟨hi, _, hs⟩ := mem_free.mp hf
  have sub : insert z B ⊆ B := hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B)
  exact ⟨z, hz, sub (mem_insert_self _ _)⟩

/-- Terminal saturation alone forces a second high site. -/
theorem high_of_saturated {d : Word}
    (hd : MixedPairCore.Proper 546 d) (hs : Saturated d) :
    ∃ z ∈ Icc 274 545, z ∈ terminal d := by
  apply high_of_covered _ (terminal_bounds d) (mem_terminal d) (TerminalGrowth546.sf_terminal hd)
  intro z hl hu
  rcases hs z (by omega) (by omega) with he | hb
  · exact Or.inl (mem_sites.mpr ⟨by omega, by omega, he⟩)
  · exact Or.inr hb

/-- Under the large-branch exclusion, every proper word has a high terminal
site. An admissible insertion would enlarge its 25-site class to size 26. -/
theorem high_of_large (hl : TerminalTwo546.Large) {d : Word}
    (hd : MixedPairCore.Proper 546 d) :
    ∃ z ∈ Icc 274 545, z ∈ terminal d := by
  obtain ⟨z, hz, hm | hf⟩ := high_or_free _ (terminal_bounds d) (mem_terminal d)
    (TerminalGrowth546.sf_terminal hd)
  · exact ⟨z, hz, hm⟩
  obtain ⟨hi, hn, hs⟩ := mem_free.mp hf
  obtain ⟨e, he, heq⟩ := TerminalGrowth546.grow hd (subset_insert z _)
    (insert_subset hi (filter_subset _ _)) hs
  exfalso
  apply TerminalTwo546.no_large hl he
  rw [heq, card_insert_of_notMem hn, (TerminalTwo546.rigid_all hl d hd).1]

end ClassicalSchur.TerminalHigh546
