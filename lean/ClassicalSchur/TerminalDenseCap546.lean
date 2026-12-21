/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalMultiples546
import ClassicalSchur.TerminalGrowth546

/-!
# Dense terminal sets and a structural input

The structure statement below is an explicit hypothesis; it is not proved in
this module. The upper bound for a terminal class also requires `NoFive`.
-/

namespace ClassicalSchur.TerminalDenseCap546
open Finset TerminalSaturation546 TerminalClosure546 TerminalGrowth546
open TerminalInsert546 MixedPairCore

/-- The needed 546-site specialization of the sum-free set structure theorem.
The three alternatives are a size bound, oddness, and the cardinality being at
most every element. This proposition is an input, not a proof of the theorem. -/
def DenseStructure546 : Prop :=
  ∀ B : Finset ℕ, SF B → B ⊆ Icc 1 546 →
    B.card ≤ 219 ∨ (∀ x ∈ B, x % 2 = 1) ∨ (∀ x ∈ B, B.card ≤ x)

/-- The structural input bounds any sum-free set containing an even site and
a site at most 219. -/
theorem cap_of_structure_even {B : Finset ℕ} (hstructure : DenseStructure546)
    (hs : SF B) (hb : B ⊆ Icc 1 546) {e : ℕ} (he : e ∈ B) (heven : e % 2 = 0)
    {c : ℕ} (hc : c ∈ B) (hc' : c ≤ 219) : B.card ≤ 219 := by
  rcases hstructure B hs hb with h | h | h
  · exact h
  · have ho := h e he
    omega
  · exact (h c hc).trans hc'

/-- The structural input bounds any sum-free set containing 546 and a site
at most 219. -/
theorem cap_of_structure {B : Finset ℕ} (hstructure : DenseStructure546)
    (hs : SF B) (hb : B ⊆ Icc 1 546) (ht : 546 ∈ B)
    {c : ℕ} (hc : c ∈ B) (hc' : c ≤ 219) : B.card ≤ 219 := by
  exact cap_of_structure_even hstructure hs hb ht (by decide) hc hc'

/-- Under `NoFive`, every colour occurs in each scaled 161-prefix in range. -/
theorem colour_in_scaled_prefix {d : Word} (hd : Proper 546 d) (hfive : NoFive)
    (i : Fin 6) {q : ℕ} (hq : 0 < q) (hbound : 161*q ≤ 546) :
    ∃ j, 1 ≤ j ∧ j ≤ 161 ∧ d (j*q) = i := by
  obtain ⟨j, hj⟩ := ColourPresence.colour_occurs (n := 161) (c := fun k ↦ d (k*q))
    (i := i) le_rfl (by
      intro a b ha hb hab
      have hmul := Nat.mul_le_mul_right q hab
      rw [Nat.add_mul] at hmul
      simpa only [Nat.add_mul] using hd (a*q) (b*q)
        (Nat.mul_pos ha hq) (Nat.mul_pos hb hq) (by omega)) (by
      intro f
      by_contra! h
      exact hfive f fun a b ha hb hab he ↦ h a b ha hb hab he.1 he.2)
  exact ⟨j, by simpa only [TwoColourCore.colour, decide_eq_true_eq] using hj⟩

/-- Conditional on both inputs, each of the six colour classes has at most
219 sites. No saturation or ordering hypothesis is required. -/
theorem colour_card_le_219 {d : Word} (hd : Proper 546 d) (hfive : NoFive)
    (hstructure : DenseStructure546) (i : Fin 6) : (sites d i).card ≤ 219 := by
  obtain ⟨c,hc,hc',hcol⟩ := colour_in_scaled_prefix hd hfive i (q := 1) (by decide) (by decide)
  obtain ⟨e,he,he',hecol⟩ := colour_in_scaled_prefix hd hfive i (q := 2) (by decide) (by decide)
  have hcB : c ∈ sites d i := mem_sites.mpr ⟨hc, by omega, by simpa using hcol⟩
  have heB : e*2 ∈ sites d i := mem_sites.mpr ⟨by omega, by omega, hecol⟩
  have hs : SF (sites d i) := by
    intro x hx y hy hxy
    obtain ⟨hx1,_,hxc⟩ := mem_sites.mp hx
    obtain ⟨hy1,_,hyc⟩ := mem_sites.mp hy
    obtain ⟨_,hxy',hxyc⟩ := mem_sites.mp hxy
    exact hd x y hx1 hy1 hxy' ⟨hxc.trans hyc.symm, hyc.trans hxyc.symm⟩
  exact cap_of_structure_even hstructure hs (filter_subset _ _) heB (by omega) hcB (by omega)

/-- Conditional on the structural input and `NoFive`, the colour class of 546
has at most 219 sites. No saturation or ordering hypothesis is required. -/
theorem terminal_card_le_219 {d : Word} (hd : Proper 546 d)
    (hfive : NoFive) (hstructure : DenseStructure546) :
    (terminal d).card ≤ 219 := by
  obtain ⟨c,hc,hc',hcol⟩ := TerminalMultiples546.terminal_in_scaled_prefix hd hfive
    (d := 1) (by decide) (by decide)
  have hcol' : d c = d 546 := by simpa using hcol
  have hct : c ∈ terminal d := by
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hcol'⟩
  apply cap_of_structure hstructure (sf_terminal hd) (filter_subset _ _) (mem_terminal d) hct
  omega

end ClassicalSchur.TerminalDenseCap546
