/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalInsert546
import ClassicalSchur.TerminalClosure546
import ClassicalSchur.TerminalSlack546

/-! # Free sites and enlarging the terminal class in a proper colouring -/
namespace ClassicalSchur.TerminalGrowth546

open Finset TerminalSaturation546 TerminalInsert546 TerminalClosure546

theorem sf_terminal {d : Word} (hd : MixedPairCore.Proper 546 d) :
    SF (terminal d) := by
  intro x hx y hy hxy
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hy).2
  have h₃ := (mem_filter.mp hxy).2
  exact hd x y (terminal_bounds d _ hx).1 (terminal_bounds d _ hy).1
    (terminal_bounds d _ hxy).2 ⟨h₁.trans h₂.symm, h₂.trans h₃.symm⟩

theorem seven_free (B : Finset ℕ) (hk : B.card ≤ 24)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B) :
    7 ≤ (free B).card :=
  TerminalSlack546.seven B _ hk hB ht (coverage B hB hs)

/-- After deleting any one nonterminal-position member of a 25-site
terminal class, at least six sites besides the deleted site are free. -/
theorem six_others {d : Word} (hd : MixedPairCore.Proper 546 d)
    (hk : (terminal d).card = 25) {z : ℕ} (hz : z ∈ terminal d) (hne : z ≠ 546) :
    6 ≤ ((free ((terminal d).erase z)).erase z).card := by
  have sub := erase_subset z (terminal d)
  have hs : SF ((terminal d).erase z) := fun x hx y hy h =>
    sf_terminal hd x (sub hx) y (sub hy) (sub h)
  have h := seven_free ((terminal d).erase z) (by rw [card_erase_of_mem hz, hk])
    (fun x hx => terminal_bounds d x (sub hx))
    (mem_erase.mpr ⟨Ne.symm hne, mem_terminal d⟩) hs
  by_cases hm : z ∈ free ((terminal d).erase z)
  · rw [card_erase_of_mem hm]
    omega
  rw [erase_eq_of_notMem hm]
  omega

/-- A sum-free enlargement of the terminal class always lifts to the word. -/
theorem grow {d : Word} (hd : MixedPairCore.Proper 546 d) {B : Finset ℕ}
    (sub : terminal d ⊆ B) (hb : B ⊆ Icc 1 546) (hs : SF B) :
    ∃ e : Word, MixedPairCore.Proper 546 e ∧ terminal e = B := by
  let e : Word := fun x => if x ∈ B then d 546 else d x
  have ht : e 546 = d 546 := by simp [e]
  have he (x : ℕ) (hx : x ∈ Icc 1 546) : e x = d 546 ↔ x ∈ B := by
    by_cases h : x ∈ B
    · simp [e, h]
    have hne : d x ≠ d 546 := fun h' => h (sub (mem_filter.mpr ⟨hx,h'⟩))
    simp [e, h, hne]
  refine ⟨e, ?_, ?_⟩
  · rintro x y hx hy hu ⟨hxy, hyz⟩
    by_cases h : e y = d 546
    · exact hs x ((he x (mem_Icc.mpr (by omega))).mp (hxy.trans h))
        y ((he y (mem_Icc.mpr (by omega))).mp h)
        ((he (x+y) (mem_Icc.mpr (by omega))).mp (hyz.symm.trans h))
    have keep (x : ℕ) (h : e x ≠ d 546) : e x = d x :=
      ite_eq_right (fun hx => h (ite_eq_left hx))
    have hn := keep x (fun h' => h (hxy.symm.trans h'))
    have hm := keep (x+y) (fun h' => h (hyz.trans h'))
    exact hd x y hx hy hu ⟨hn.symm.trans (hxy.trans (keep y h)),
      (keep y h).symm.trans (hyz.trans hm)⟩
  · ext x
    rw [terminal, sites, mem_filter, ht]
    exact ⟨fun h => (he x h.1).mp h.2, fun h => ⟨hb h, (he x (hb h)).mpr h⟩⟩

theorem remove {d : Word} (hd : MixedPairCore.Proper 546 d)
    {z : ℕ} (hzmem : z ∈ terminal d) (hz : z ≠ 546) {i : Fin 6} (hi : i ≠ d 546) (hf : ¬ Blocked d i z) :
    ∃ e : Word, MixedPairCore.Proper 546 e ∧ terminal e = (terminal d).erase z := by
  obtain ⟨hl, hu⟩ := terminal_bounds d z hzmem
  refine ⟨_, proper_put hd hl hu hf, ?_⟩
  ext x
  by_cases h : x = z
  · subst x
    simp [terminal, sites, put, Ne.symm hz, hi]
  simp [terminal, sites, put, Ne.symm hz, h]

end ClassicalSchur.TerminalGrowth546
