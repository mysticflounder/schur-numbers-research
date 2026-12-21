/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalLowPairDeficit546

/-! Single-site and summed lower bounds for the low-pair deficit. -/

namespace ClassicalSchur.TerminalLowPairDeficit546
open Finset TerminalHighLow546 TerminalOneHigh546

/-- A small site yields many distinct impossible cross pairs. -/
theorem single_small_deficit (C L : Finset ℕ) (hLC : L ⊆ C)
    (hc : ∀ x ∈ C, x ≤ 272) (hlarge : ∀ x ∈ C \ L, 136 ≤ x)
    {c : ℕ} (hcL : c ∈ L) (hc1 : 1 ≤ c) (hc135 : c ≤ 135) :
    (C \ L).card - (c - 1) ≤ (badPairs C L).card := by
  classical
  let R := C \ L
  let good := R.filter (fun b => b+c ≤ 273)
  let bad := R.filter (fun b => ¬ b+c ≤ 273)
  have hi : good.card ≤ (badPairs C L).card := by
    apply card_le_card_of_injOn (fun b => s(c,b))
    · intro b hb
      obtain ⟨hbR,hbadd⟩ := mem_filter.mp hb
      have hbC := (mem_sdiff.mp hbR).1
      have hbnot := (mem_sdiff.mp hbR).2
      apply mem_filter.mpr
      constructor
      · exact mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨hLC hcL,hbC⟩,
          fun h => hbnot (mk_mem_sym2_iff.mp h).2⟩
      · simpa [ssum, Nat.add_comm] using hbadd
    · intro a ha b hb he
      rcases Sym2.eq_iff.mp he with h | h
      · exact h.2
      · have hbR := (mem_filter.mp hb).1
        have hb136 := hlarge b hbR
        omega
  have hbadsub : bad ⊆ Icc (274-c) 272 := by
    intro b hb
    have ⟨hbR,hbadd⟩ := mem_filter.mp hb
    have hbC := (mem_sdiff.mp hbR).1
    have hb272 := hc b hbC
    exact mem_Icc.mpr ⟨by omega,hb272⟩
  have hbcard := card_le_card hbadsub
  simp only [Nat.card_Icc] at hbcard
  have hsplit := card_filter_add_card_filter_not (s := R) (fun b => b+c ≤ 273)
  change good.card + bad.card = R.card at hsplit
  change R.card - (c-1) ≤ (badPairs C L).card
  omega
end ClassicalSchur.TerminalLowPairDeficit546

namespace ClassicalSchur.TerminalLowPairDeficit546

open Finset TerminalHighLow546 TerminalOneHigh546

/-- Every small site has at least this many eligible large partners. -/
theorem eligible_large_card (C L : Finset ℕ)
    (hc : ∀ x ∈ C, x ≤ 272) {c : ℕ} (hc1 : 1 ≤ c) (hc135 : c ≤ 135) :
    (C \ L).card - (c - 1) ≤ ((C \ L).filter (fun b => b+c ≤ 273)).card := by
  classical
  let R := C \ L
  let good := R.filter (fun b => b+c ≤ 273)
  let bad := R.filter (fun b => ¬ b+c ≤ 273)
  have hbadsub : bad ⊆ Icc (274-c) 272 := by
    intro b hb
    have ⟨hbR,hbadd⟩ := mem_filter.mp hb
    have hb272 := hc b (mem_sdiff.mp hbR).1
    exact mem_Icc.mpr ⟨by omega,hb272⟩
  have hbcard := card_le_card hbadsub
  simp only [Nat.card_Icc] at hbcard
  have hsplit := card_filter_add_card_filter_not (s := R) (fun b => b+c ≤ 273)
  change good.card + bad.card = R.card at hsplit
  change R.card - (c-1) ≤ good.card
  omega

/-- The cross-pair deficit contributions of distinct small sites add. -/
theorem summed_small_deficit (C L : Finset ℕ) (hLC : L ⊆ C)
    (hc : ∀ x ∈ C, x ≤ 272) (hlarge : ∀ x ∈ C \ L, 136 ≤ x)
    (hsmall : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 135) :
    (∑ c ∈ L, ((C \ L).card - (c - 1))) ≤ (badPairs C L).card := by
  classical
  let R := C \ L
  let T := L.sigma (fun c => R.filter (fun b => b+c ≤ 273))
  have hsum : (∑ c ∈ L, (R.card - (c - 1))) ≤ T.card := by
    rw [show T.card = ∑ c ∈ L, (R.filter (fun b => b+c ≤ 273)).card from card_sigma _ _]
    apply sum_le_sum
    intro c hcL
    exact eligible_large_card C L hc (hsmall c hcL).1 (hsmall c hcL).2
  have hinj : T.card ≤ (badPairs C L).card := by
    apply card_le_card_of_injOn (fun p : (c : ℕ) × ℕ => s(p.1,p.2))
    · intro p hp
      obtain ⟨hpL,hpR,hpsum⟩ := by simpa [T, mem_sigma, mem_filter] using hp
      have hpC := (mem_sdiff.mp hpR).1
      have hpnot := (mem_sdiff.mp hpR).2
      apply mem_filter.mpr
      constructor
      · exact mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨hLC hpL,hpC⟩,
          fun h => hpnot (mk_mem_sym2_iff.mp h).2⟩
      · simpa [ssum, Nat.add_comm] using hpsum
    · intro p hp q hq he
      have hpL : p.1 ∈ L := (mem_sigma.mp hp).1
      have hpR : p.2 ∈ R := (mem_filter.mp (mem_sigma.mp hp).2).1
      have hqL : q.1 ∈ L := (mem_sigma.mp hq).1
      have hqR : q.2 ∈ R := (mem_filter.mp (mem_sigma.mp hq).2).1
      rcases Sym2.eq_iff.mp he with h | h
      · cases p; cases q; simp_all
      · have := (hsmall p.1 hpL).2
        have := hlarge q.2 hqR
        omega
  exact hsum.trans hinj

end ClassicalSchur.TerminalLowPairDeficit546
