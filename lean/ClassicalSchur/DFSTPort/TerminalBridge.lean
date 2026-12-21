/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.DFSTPort.Structure
import ClassicalSchur.TerminalDenseCap546

/-! The dense-set structure proof supplies the 546-site cap input. -/

namespace ClassicalSchur.DFSTPort
open Finset TerminalDenseCap546 TerminalInsert546

theorem dense_structure_546 : DenseStructure546 := by
  intro B hsf hb
  by_cases hsmall : B.card ≤ 219
  · exact Or.inl hsmall
  · have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hpos : ∀ x ∈ B, 0 < x := by
      intro x hx
      have := mem_Icc.mp (hb hx)
      omega
    have hsum : SumFree (B : Set ℕ) := by
      intro x hx y hy hxy
      exact hsf x hx y hy hxy
    have hmax : B.max' hne ≤ 546 := (mem_Icc.mp (hb (B.max'_mem hne))).2
    have hthreshold : 2 * B.max' hne + 4 < 5 * B.card := by omega
    rcases dfstTheorem11 B hne hpos hsum hthreshold with hodd | hmin
    · exact Or.inr (Or.inl hodd)
    · right
      right
      intro x hx
      exact hmin.trans (B.min'_le x hx)

theorem terminal_card_le_219 {d : TerminalSaturation546.Word}
    (hd : MixedPairCore.Proper 546 d) (hfive : MixedPairCore.NoFive) :
    (TerminalClosure546.terminal d).card ≤ 219 :=
  TerminalDenseCap546.terminal_card_le_219 hd hfive dense_structure_546

theorem colour_card_le_219 {d : TerminalSaturation546.Word}
    (hd : MixedPairCore.Proper 546 d) (hfive : MixedPairCore.NoFive) (i : Fin 6) :
    (TerminalSaturation546.sites d i).card ≤ 219 :=
  TerminalDenseCap546.colour_card_le_219 hd hfive dense_structure_546 i

/-- Nonterminal colours have the sharper cap because their maximum is at most 545. -/
theorem colour_card_le_218_of_ne_terminal {d : TerminalSaturation546.Word}
    (hd : MixedPairCore.Proper 546 d) (hfive : MixedPairCore.NoFive) (i : Fin 6)
    (hi : i ≠ d 546) : (TerminalSaturation546.sites d i).card ≤ 218 := by
  let B := TerminalSaturation546.sites d i
  obtain ⟨c,hc,hc',hcol⟩ := TerminalDenseCap546.colour_in_scaled_prefix hd hfive i
    (q := 1) (by decide) (by decide)
  obtain ⟨e,he,he',hecol⟩ := TerminalDenseCap546.colour_in_scaled_prefix hd hfive i
    (q := 2) (by decide) (by decide)
  have hcB : c ∈ B := TerminalSaturation546.mem_sites.mpr ⟨hc, by omega, by simpa using hcol⟩
  have heB : e*2 ∈ B := TerminalSaturation546.mem_sites.mpr ⟨by omega, by omega, hecol⟩
  have hne : B.Nonempty := ⟨c,hcB⟩
  have hpos : ∀ x ∈ B, 0 < x := by
    intro x hx
    have := (TerminalSaturation546.mem_sites.mp hx).1
    omega
  have hsf : SumFree (B : Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨hx1,_,hxc⟩ := TerminalSaturation546.mem_sites.mp hx
    obtain ⟨hy1,_,hyc⟩ := TerminalSaturation546.mem_sites.mp hy
    obtain ⟨_,hxy',hxyc⟩ := TerminalSaturation546.mem_sites.mp hxy
    exact hd x y hx1 hy1 hxy' ⟨hxc.trans hyc.symm, hyc.trans hxyc.symm⟩
  have hmax : B.max' hne ≤ 545 := by
    have hm := TerminalSaturation546.mem_sites.mp (B.max'_mem hne)
    have hn : B.max' hne ≠ 546 := by
      intro heq
      apply hi
      simpa [heq] using hm.2.2.symm
    omega
  change B.card ≤ 218
  by_contra hbad
  have hthreshold : 2 * B.max' hne + 4 < 5 * B.card := by omega
  rcases dfstTheorem11 B hne hpos hsf hthreshold with hodd | hmin
  · have heven := hodd (e*2) heB
    omega
  · have hminc := B.min'_le c hcB
    omega

/-- Dense colour classes are bounded in terms of their own maximum. -/
theorem colour_size_max_bound {d : TerminalSaturation546.Word}
    (hd : MixedPairCore.Proper 546 d) (hfive : MixedPairCore.NoFive) (i : Fin 6)
    (hbig : 162 ≤ (TerminalSaturation546.sites d i).card) :
    ∀ hne : (TerminalSaturation546.sites d i).Nonempty,
      5 * (TerminalSaturation546.sites d i).card ≤
        2 * (TerminalSaturation546.sites d i).max' hne + 4 := by
  intro hne
  let B := TerminalSaturation546.sites d i
  obtain ⟨c,hc,hc',hcol⟩ := TerminalDenseCap546.colour_in_scaled_prefix hd hfive i
    (q := 1) (by decide) (by decide)
  obtain ⟨e,he,he',hecol⟩ := TerminalDenseCap546.colour_in_scaled_prefix hd hfive i
    (q := 2) (by decide) (by decide)
  have hcB : c ∈ B := TerminalSaturation546.mem_sites.mpr ⟨hc, by omega, by simpa using hcol⟩
  have heB : e*2 ∈ B := TerminalSaturation546.mem_sites.mpr ⟨by omega, by omega, hecol⟩
  have hpos : ∀ x ∈ B, 0 < x := by
    intro x hx
    have := (TerminalSaturation546.mem_sites.mp hx).1
    omega
  have hsf : SumFree (B : Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨hx1,_,hxc⟩ := TerminalSaturation546.mem_sites.mp hx
    obtain ⟨hy1,_,hyc⟩ := TerminalSaturation546.mem_sites.mp hy
    obtain ⟨_,hxy',hxyc⟩ := TerminalSaturation546.mem_sites.mp hxy
    exact hd x y hx1 hy1 hxy' ⟨hxc.trans hyc.symm, hyc.trans hxyc.symm⟩
  change 5 * B.card ≤ 2 * B.max' hne + 4
  change 162 ≤ B.card at hbig
  by_contra hbad
  have hthreshold : 2 * B.max' hne + 4 < 5 * B.card := by omega
  rcases dfstTheorem11 B hne hpos hsf hthreshold with hodd | hmin
  · have heven := hodd (e*2) heB
    omega
  · have hminc := B.min'_le c hcB
    omega

end ClassicalSchur.DFSTPort
