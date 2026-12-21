/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalOneHigh546
import ClassicalSchur.TerminalMultiples546
/-! Conditional exclusion of the one-high-544 case above the certified size threshold. -/

open Finset

namespace ClassicalSchur.Terminal544Classification

set_option maxRecDepth 4096 in
theorem maximal_independent_odd (C : Finset ℕ)
    (hbound : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 271)
    (hn : ∀ x ∈ C, x+1 ∉ C)
    (hc : 136 ≤ C.card) :
    ∀ j, j ≤ 135 → 2*j+1 ∈ C := by
  let D := C.image (·+1)
  have hdis : Disjoint C D := by
    apply disjoint_left.mpr
    intro x hx hd
    obtain ⟨y,hy,he⟩ := mem_image.mp hd
    exact hn y hy (he ▸ hx)
  have hsub : C ∪ D ⊆ Icc 1 272 := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · have h := hbound x hx
      exact mem_Icc.mpr (by omega)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have h := hbound y hy
      exact mem_Icc.mpr (by omega)
  have hD : D.card = C.card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  have hun : (C ∪ D).card = C.card + C.card := by rw [card_union_of_disjoint hdis,hD]
  have hI : (Icc 1 272).card = 272 := by decide
  have hcover : Icc 1 272 ⊆ C ∪ D := by
    apply (eq_of_subset_of_card_le hsub ?_).ge
    rw [hun,hI]
    omega
  have one : 1 ∈ C := by
    rcases mem_union.mp (hcover (mem_Icc.mpr ⟨by omega,by omega⟩ : 1 ∈ Icc 1 272)) with h | h
    · exact h
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      have := hbound y hy
      omega
  intro j hj
  induction j with
  | zero => simpa using one
  | succ j ih =>
    have hold : 2*j+1 ∈ C := ih (by omega)
    have heven : 2*j+2 ∉ C := by simpa using hn (2*j+1) hold
    have hw : 2*j+3 ∈ Icc 1 272 := mem_Icc.mpr (by omega)
    rcases mem_union.mp (hcover hw) with h | h
    · simpa [Nat.mul_succ] using h
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      have : y = 2*j+2 := by omega
      exact (heven (this ▸ hy)).elim


open MixedPairCore TerminalSaturation546 TerminalClosure546 TerminalOneHigh546

set_option maxRecDepth 4096 in
theorem excluded_of_card_ge_138 {c : Word} (hp : Proper 546 c) (hs : Saturated c)
    (ht : 544 ∈ terminal c)
    (hone : ∀ z ∈ terminal c, 274 ≤ z → z ≤ 545 → z = 544)
    (hk : 138 ≤ (terminal c).card) (hfive : NoFive) : False := by
  let B := terminal c
  let C := B.filter (· ≤ 271)
  have hmid : 273 ∉ B := by
    intro h
    have he := (mem_sites.mp h).2.2
    exact hp 273 273 (by decide) (by decide) (by decide) ⟨rfl, by simpa using he⟩
  have h272 : 272 ∉ B := by
    intro h
    have he := (mem_sites.mp h).2.2
    have he' := (mem_sites.mp ht).2.2
    exact hp 272 272 (by decide) (by decide) (by decide) ⟨rfl, by simpa using he.trans he'.symm⟩
  have htop : 546 ∈ B := mem_terminal c
  have hb : B = full C := by
    ext z
    constructor
    · intro hz
      have ⟨z1,z2,_⟩ := mem_sites.mp hz
      by_cases hl : z ≤ 271
      · simp [full, C, hz, hl]
      by_cases ht : z = 546
      · simp [full, ht]
      have hzmid : z ≠ 273 := by intro he; subst z; exact hmid hz
      have hz272 : z ≠ 272 := by intro he; subst z; exact h272 hz
      have : z = 544 := hone z hz (by omega) (by omega)
      simp [full, this]
    · intro hz
      simp only [full, mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact ht
      · exact htop
      · exact (mem_filter.mp hz).1
  have hC : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 271 := by
    intro x hx
    exact ⟨(mem_sites.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hcov545 : (∃ a ∈ full C, ∃ b ∈ full C, a+b=545) ∨
      (∃ a ∈ full C, ∃ b ∈ full C, a+545=b) := by
    rcases hs 545 (by decide) (by decide) with he | hblock
    · have hm : 545 ∈ B := mem_sites.mpr ⟨by decide,by decide,he⟩
      have ht' := hone 545 hm (by decide) (by decide)
      omega
    · rcases hblock with ⟨a,ha,b,hbb,he⟩ | ⟨a,ha,b,hbb,he⟩ | hdouble
      · exact Or.inl ⟨a,hb ▸ ha,b,hb ▸ hbb,he⟩
      · exact Or.inr ⟨a,hb ▸ ha,b,hb ▸ hbb,he⟩
      · have := (mem_sites.mp hdouble).2.1
        omega
  have h1 : 1 ∈ C := force_one C (fun x hx => ⟨(hC x hx).1, by have := (hC x hx).2; omega⟩) hcov545
  have hcardC : 136 ≤ C.card := by
    have htC : 544 ∉ C := by intro h; have := hC 544 h; omega
    have htC' : 546 ∉ C := by intro h; have := hC 546 h; omega
    change 138 ≤ B.card at hk
    rw [hb, full, card_insert_of_notMem (by simp [htC]), card_insert_of_notMem htC'] at hk
    omega
  have hnc : ∀ x ∈ C, x+1 ∉ C := by
    intro x hx hx'
    have h1c := (mem_sites.mp (mem_filter.mp h1).1).2.2
    have hxc := (mem_sites.mp (mem_filter.mp hx).1).2.2
    have hxc' := (mem_sites.mp (mem_filter.mp hx').1).2.2
    have hxbound := hC x hx
    exact hp 1 x (by decide) (by omega) (by omega)
      ⟨h1c.trans hxc.symm, by simpa [Nat.add_comm] using hxc.trans hxc'.symm⟩
  have hodds := maximal_independent_odd C hC hnc hcardC
  obtain ⟨x,hx,hxup,heven,hcolor⟩ := TerminalMultiples546.terminal_even_le_322 hp hfive
  have hxB : x ∈ B := mem_sites.mpr ⟨hx,by omega,hcolor⟩
  have hxlow : x ≤ 271 := by
    by_contra hn
    have hne272 : x ≠ 272 := by intro e; subst x; exact h272 hxB
    have hne273 : x ≠ 273 := by intro e; subst x; exact hmid hxB
    have := hone x hxB (by omega) (by omega)
    omega
  have hxC : x ∈ C := mem_filter.mpr ⟨hxB,hxlow⟩
  obtain ⟨j,hj⟩ := heven
  have hjle : j ≤ 135 := by omega
  have hodd := hodds j hjle
  have hcontra := hnc x hxC
  apply hcontra
  have : x+1 = 2*j+1 := by omega
  simpa [this] using hodd

end ClassicalSchur.Terminal544Classification
