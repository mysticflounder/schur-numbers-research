/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalThreeSound546
import ClassicalSchur.TerminalClosure546
import ClassicalSchur.TerminalGrowth546

/-!
# Three insertions into a 24-site class, and the case of 26 terminal positions

Every sum-free set of 24 positions in `[1, 546]` that contains 546 admits three
simultaneous insertions, all below 273 or all above 273. So a proper word with at most
24 terminal positions gives one with 27. If no proper word has more than 26, every
proper word has 25 or 26 and at least 24 split pairs.

Source: `research/obstruction-closure-matrix/small-certificate/three/README.md`.
-/

namespace ClassicalSchur.TerminalThree546
open Finset TerminalInsert546 TerminalGrowth546 TerminalSaturation546
open TerminalClosure546 ObstructionClosure546

/-- Three sites on one side of the midpoint can enter together. -/
theorem three (B : Finset ℕ) (hk : B.card = 24) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hs : SF B) :
    Triple B ((free B).filter fun x => x ≤ 272) ∨
      Triple B ((free B).filter fun x => 273 < x) := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨hl, hh⟩ := hn
  have h273 : 273 ∉ B := fun h => hs 273 h 273 h h546
  have fb := bounds B h546
  have f546 : 546 ∉ free B := fun h => (mem_free.mp h).2.1 h546
  refine not_few (A := B.erase 546) (F := free B) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem h546, hk]
  · intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    have := hB x hx
    exact ⟨this.1, by omega, fun e => h273 (e ▸ hx)⟩
  · intro z h1 h2 h3
    have mem {x : ℕ} (hx : x ∈ B) (hne : x ≠ 546) : x ∈ B.erase 546 := mem_erase.mpr ⟨hne, hx⟩
    rcases coverage B hB hs z h1 (by omega) with c | c | ⟨a, ha, b, hb, c⟩ | ⟨a, ha, b, hb, c⟩ | c
    · exact Or.inl c
    · exact Or.inr (Or.inl (mem c (by omega)))
    · have a1 := hB a ha
      have b1 := hB b hb
      have ha := mem ha (by omega)
      have hb := mem hb (by omega)
      rcases lt_trichotomy a b with k | k | k
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, k, Or.inr c.symm⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hb, a, ha, k, Or.inr (by omega)⟩))))
    · have b1 := hB b hb
      have ha := mem ha (by omega)
      by_cases e : b = 546
      · exact Or.inr (Or.inr (Or.inl ⟨a, ha, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨a, ha, b, mem hb e, by omega, Or.inl (by omega)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * z, mem c (by omega), rfl⟩)))
  · exact high_card hs _ (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2) hh
      fun x hx => (hB x hx).2
  · exact low_weight _ tail_le _ (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2) hl
  · intro z hz
    have := fb z hz
    have : z ≠ 546 := fun e => f546 (e ▸ hz)
    omega

/-- A proper word with at most 24 terminal positions gives one with 27. -/
theorem grow27 {d : Word} (hd : MixedPairCore.Proper 546 d) (hk : (terminal d).card ≤ 24) :
    ∃ e : Word, MixedPairCore.Proper 546 e ∧ (terminal e).card = 27 := by
  classical
  obtain ⟨c, hc, _, sub, _, hl, _⟩ := TerminalClosure546.normalized hd
  obtain ⟨B, hdB, hBc, hkB⟩ := exists_subsuperset_card_eq sub hk (by omega)
  have hB : B ⊆ Icc 1 546 := fun x hx => (mem_filter.mp (hBc hx)).1
  have hs : SF B := fun x hx y hy h => sf_terminal hc x (hBc hx) y (hBc hy) (hBc h)
  have key {S : Finset ℕ} (hS : S ⊆ free B) (h : Triple B S) :
      ∃ e : Word, MixedPairCore.Proper 546 e ∧ (terminal e).card = 27 := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hsf⟩ := h
    obtain ⟨xI, xn, _⟩ := mem_free.mp (hS hx)
    obtain ⟨yI, yn, _⟩ := mem_free.mp (hS hy)
    obtain ⟨zI, zn, _⟩ := mem_free.mp (hS hz)
    obtain ⟨e, he, heq⟩ := grow hd (B := insert x (insert y (insert z B)))
      (fun _ h => by simp [hdB h]) (insert_subset xI (insert_subset yI (insert_subset zI hB))) hsf
    refine ⟨e, he, ?_⟩
    rw [heq, card_insert_of_notMem (by simp [hxy.ne, (hxy.trans hyz).ne, xn]),
      card_insert_of_notMem (by simp [hyz.ne, yn]), card_insert_of_notMem zn, hkB]
  rcases three B hkB (fun x hx => mem_Icc.mp (hB hx)) (hdB (mem_terminal d)) hs with h | h
  · exact key (filter_subset _ _) h
  · exact key (filter_subset _ _) h

/-- If no proper word has more than 26 terminal positions, every proper word has
25 or 26 of them and at least 24 split pairs. -/
theorem of_max26 (hK : ∀ e : Word, MixedPairCore.Proper 546 e → (terminal e).card ≤ 26)
    {d : Word} (hd : MixedPairCore.Proper 546 d) :
    ((terminal d).card = 25 ∨ (terminal d).card = 26) ∧ 24 ≤ (mixedLabels d).length := by
  have h1 := hK d hd
  have h2 : ¬ (terminal d).card ≤ 24 := fun h => by
    obtain ⟨e, he, hc⟩ := grow27 hd h
    have := hK e he
    omega
  have h3 := terminal_card_le_splits hd
  change (terminal d).card ≤ _ at h3
  omega

end ClassicalSchur.TerminalThree546
