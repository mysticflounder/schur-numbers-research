/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalRotation546
import ClassicalSchur.TerminalGrowth546
import ClassicalSchur.TerminalCapacity546
import ClassicalSchur.TerminalCoverTree546.H0
import ClassicalSchur.TerminalCoverTree546.H1
import ClassicalSchur.TerminalCoverTree546.H2
import ClassicalSchur.TerminalCoverTree546.H3
import ClassicalSchur.TerminalCoverTree546.H4

/-!
# At most four terminal positions below 546 give 75 terminal positions

The terminal class of a proper word of length 546 with at most four members below 546 has room for
so many simultaneous insertions above 273 that some proper word has 75 terminal positions.
A finite certificate shows that every sum-free set of at most four distances lies in the good set of
an interval of residues, with the density that is needed.

Source: `research/obstruction-closure-matrix/small-certificate/few-sites/README.md`.
-/

namespace ClassicalSchur.TerminalFewSites546
open Finset TerminalInsert546 TerminalGrowth546 TerminalSaturation546 TerminalClosure546
open ObstructionClosure546 TerminalRotation546 TerminalCoverSound546

/-- Members of `S` up to 272, filled up to four entries with 272. -/
private def entries (S : Finset ℕ) : Multiset ℕ :=
  (S.filter (· ≤ 272)).val + Multiset.replicate (4 - (S.filter (· ≤ 272)).card) 272

/-- The certificate for `h` members up to 136 allows for this many free sites. -/
private def sites : ℕ → ℕ
  | 0 => 258
  | 1 => 259
  | 2 => 260
  | 3 => 262
  | _ => 268

set_option exponentiation.threshold 300 in
private theorem arc_exists {S : Finset ℕ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 546) (hs : SF S)
    (hp : (S.filter (· ≤ 272)).card ≤ 4) :
    ∃ m j w, w ≤ m ∧ 69 * m < w * sites (S.filter (· ≤ 136)).card ∧
      ∀ d ∈ S, d ≤ 271 → w ≤ j * d % m ∧ j * d % m + w ≤ m := by
  set P := S.filter (· ≤ 272) with hP
  set H := S.filter (· ≤ 136) with hH
  have hHP : H ⊆ P := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, by omega⟩
  have hle := card_le_card hHP
  have mem {x : ℕ} (hx : x ∈ entries S) : x = 272 ∨ x ∈ S := by
    rcases Multiset.mem_add.mp hx with h | h
    · exact Or.inr (mem_filter.mp h).1
    · exact Or.inl (Multiset.eq_of_mem_replicate h)
  have hfree : Free (entries S) := by
    intro x hx y hy z hz px py hz' e
    have hx := (mem hx).resolve_left (by omega)
    have hy := (mem hy).resolve_left (by omega)
    have hz := (mem hz).resolve_left (by omega)
    exact hs x hx y hy (e ▸ hz)
  have hpos : ∀ x ∈ entries S, 1 ≤ x := fun x hx => by
    rcases mem hx with rfl | h
    · norm_num
    · exact (hS x h).1
  -- distribution over the two starting cells
  set U : Multiset ℕ := (P \ H).val + Multiset.replicate (4 - P.card) 272 with hU
  have split : entries S = H.val + U := by
    have e : P.val = H.val + (P \ H).val := by
      rw [sdiff_val, add_comm, Multiset.sub_add_cancel (val_le_iff.mpr hHP)]
    rw [hU, ← add_assoc, ← e]
    rfl
  have cU : Multiset.card U = 4 - H.card := by
    rw [hU, Multiset.card_add, Multiset.card_replicate, ← Finset.card_def, card_sdiff_of_subset hHP]
    omega
  have lowBit : ∀ x ∈ H.val, (2 ^ 137 - 2 : ℕ).testBit x = true := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.mp (show x ∈ H from hx)
    have := (hS x h1).1
    interval_cases x <;> decide +kernel
  have highBit : ∀ x ∈ U, (2 ^ 273 - 2 ^ 137 : ℕ).testBit x = true := fun x hx => by
    have : 137 ≤ x ∧ x ≤ 272 := by
      rcases Multiset.mem_add.mp hx with h | h
      · obtain ⟨h1, h2⟩ := mem_sdiff.mp (show x ∈ P \ H from h)
        obtain ⟨h3, h4⟩ := mem_filter.mp h1
        refine ⟨?_, h4⟩
        by_contra hc
        exact h2 (mem_filter.mpr ⟨h3, by omega⟩)
      · rw [Multiset.eq_of_mem_replicate h]; norm_num
    obtain ⟨h1, h2⟩ := this
    interval_cases x <;> decide +kernel
  have finish {F T i : ℕ} (h : Arc F T i)
      (hall : ∀ x ∈ entries S, (TerminalChecker546.lane T 273 i).testBit x = true) :
      ∃ m j w, w ≤ m ∧ 69 * m < w * F ∧
        ∀ d ∈ S, d ≤ 271 → w ≤ j * d % m ∧ j * d % m + w ≤ m := by
    obtain ⟨m, j, w, h1, h2, h3⟩ := h
    exact ⟨m, j, w, h1, h2, fun d hd hd' => h3 d (hall d (Multiset.mem_add.mpr
      (Or.inl (mem_filter.mpr ⟨hd, by omega⟩)))) hd'⟩
  have both {n : ℕ} (hn : H.card = n) (h0 : n ≠ 0) (h4 : n < 4) :
      Fits [8 * (2 ^ 137 - 2) + n, 8 * (2 ^ 273 - 2 ^ 137) + (4 - n)] (entries S) := by
    refine ⟨by omega, H.val, U, split, ?_, ?_, by omega, U, 0, (add_zero _).symm, ?_, ?_, rfl⟩
    · change H.card = _; omega
    · rwa [show (8 * (2 ^ 137 - 2) + n) / 8 = 2 ^ 137 - 2 by omega]
    · omega
    · rwa [show (8 * (2 ^ 273 - 2 ^ 137) + (4 - n)) / 8 = 2 ^ 273 - 2 ^ 137 by omega]
  have h4 : H.card ≤ 4 := hle.trans hp
  obtain hn | hn | hn | hn | hn : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 ∨
    H.card = 4 := by omega
  · have hf : Fits [8 * (2 ^ 273 - 2 ^ 137) + 4] (entries S) := by
      refine ⟨by norm_num, U, 0, ?_, ?_, ?_, rfl⟩
      · rw [split, card_eq_zero.mp hn]; simp
      · rw [cU, hn]; norm_num
      · rwa [show (8 * (2 ^ 273 - 2 ^ 137) + 4) / 8 = 2 ^ 273 - 2 ^ 137 by omega]
    obtain ⟨i, hi, hall⟩ := TerminalCoverTree546.H0.closed hfree hpos hf
    rw [hn]; exact finish (TerminalCoverTree546.H0.arc hi) hall
  · obtain ⟨i, hi, hall⟩ := TerminalCoverTree546.H1.closed hfree hpos
      (both hn (by norm_num) (by norm_num))
    rw [hn]; exact finish (TerminalCoverTree546.H1.arc hi) hall
  · obtain ⟨i, hi, hall⟩ := TerminalCoverTree546.H2.closed hfree hpos
      (both hn (by norm_num) (by norm_num))
    rw [hn]; exact finish (TerminalCoverTree546.H2.arc hi) hall
  · obtain ⟨i, hi, hall⟩ := TerminalCoverTree546.H3.closed hfree hpos
      (both hn (by norm_num) (by norm_num))
    rw [hn]; exact finish (TerminalCoverTree546.H3.arc hi) hall
  · have hf : Fits [8 * (2 ^ 137 - 2) + 4] (entries S) := by
      refine ⟨by norm_num, H.val, 0, ?_, ?_, ?_, rfl⟩
      · have hU0 : U = 0 := Multiset.card_eq_zero.mp (by rw [cU, hn])
        rw [split, hU0]
      · change H.card = _; rw [hn]; norm_num
      · rwa [show (8 * (2 ^ 137 - 2) + 4) / 8 = 2 ^ 137 - 2 by norm_num]
    obtain ⟨i, hi, hall⟩ := TerminalCoverTree546.H4.closed hfree hpos hf
    rw [hn]; exact finish (TerminalCoverTree546.H4.arc hi) hall

/-- A sum-free set with 546 and at most four smaller members can grow to 75 members by
insertions above 273. -/
theorem insertions {S : Finset ℕ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 546) (h546 : 546 ∈ S) (hs : SF S)
    (hk : S.card ≤ 5) : ∃ Y ⊆ high S, 75 ≤ (S ∪ Y).card ∧ SF (S ∪ Y) := by
  classical
  have mid : 273 ∉ S := fun h => hs 273 h 273 h h546
  have parts : (S.filter (· ≤ 272)).card + ((S.erase 546).filter (273 < ·)).card + 1 = S.card := by
    rw [← card_erase_add_one h546, ← card_union_of_disjoint]
    · congr 2
      ext x
      simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨by omega, h1⟩
        · exact h1
      · rintro ⟨h1, h2⟩
        by_cases h : x ≤ 272
        · exact Or.inl ⟨h2, h⟩
        · exact Or.inr ⟨⟨h1, h2⟩, by have : x ≠ 273 := fun e => mid (e ▸ h2); omega⟩
    · refine disjoint_left.mpr fun x h1 h2 => ?_
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
  by_cases h1 : S.card = 1
  · have hS1 : S = {546} := by
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      rw [ha, mem_singleton] at h546
      rw [ha, h546]
    have hb := high_card hS h546 hs
    have h0 : (S.filter (· ≤ 136)).card ≤ (S.filter (· ≤ 272)).card :=
      card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, by
        have := (mem_filter.mp hx).2; omega⟩
    have hp : (S.filter (· ≤ 272)).card = 0 := by omega
    have hh : (S.filter (· ≤ 136)).card = 0 := by omega
    have hq : ((S.erase 546).filter (273 < ·)).card = 0 := by omega
    rw [hp, hh, hq] at hb
    norm_num at hb
    refine ⟨high S, Subset.refl _, ?_, together hS hs (Subset.refl _) fun x hx y hy d hd e => ?_⟩
    · exact (by omega : 75 ≤ (high S).card).trans (card_le_card subset_union_right)
    · rw [hS1, mem_singleton] at hd
      have := (mem_filter.mp hx).2
      have := (mem_Icc.mp (mem_free.mp (mem_filter.mp hy).1).1).2
      omega
  obtain ⟨m, j, w, hw, hF, hD⟩ := arc_exists hS hs (by omega)
  obtain ⟨Y, hY, hc, hd⟩ := rotate (high S) (S.filter (· ≤ 271)) hw
    fun d hd => hD d (mem_filter.mp hd).1 (mem_filter.mp hd).2
  have range {y : ℕ} (hy : y ∈ Y) : 274 ≤ y ∧ y ≤ 545 ∧ y ∉ S := by
    obtain ⟨h1, h2⟩ := mem_filter.mp (hY hy)
    obtain ⟨h3, h4, _⟩ := mem_free.mp h1
    have := (mem_Icc.mp h3).2
    have : y ≠ 546 := fun e => h4 (e ▸ h546)
    exact ⟨h2, by omega, h4⟩
  refine ⟨Y, hY, ?_, together hS hs hY fun x hx y hy d hd' e => ?_⟩
  · rw [card_union_of_disjoint (disjoint_right.mpr fun y hy => (range hy).2.2)]
    have hb := high_card hS h546 hs
    have hle : (S.filter (· ≤ 136)).card ≤ (S.filter (· ≤ 272)).card :=
      card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, by
        have := (mem_filter.mp hx).2; omega⟩
    set p := (S.filter (· ≤ 272)).card
    set q := ((S.erase 546).filter (273 < ·)).card
    set h := (S.filter (· ≤ 136)).card
    set f := (high S).card
    set y := Y.card
    by_contra hn
    have w0 : 0 < w := Nat.pos_of_ne_zero fun e => by simp [e] at hF
    have key : 69 * f ≤ y * sites h ∧
        (0 < y → 69 * f < y * sites h) := by
      constructor
      · refine Nat.le_of_mul_le_mul_left (c := w) ?_ w0
        calc w * (69 * f) = 69 * (w * f) := by ring
          _ ≤ 69 * (m * y) := Nat.mul_le_mul_left _ hc
          _ = 69 * m * y := by ring
          _ ≤ w * sites h * y := Nat.mul_le_mul_right _ hF.le
          _ = w * (y * sites h) := by ring
      · intro hy
        refine Nat.lt_of_mul_lt_mul_left (a := w) ?_
        calc w * (69 * f) = 69 * (w * f) := by ring
          _ ≤ 69 * (m * y) := Nat.mul_le_mul_left _ hc
          _ = 69 * m * y := by ring
          _ < w * sites h * y := Nat.mul_lt_mul_of_pos_right hF hy
          _ = w * (y * sites h) := by ring
    have hp : p ≤ 4 := by omega
    have hq : q ≤ 4 := by omega
    have hh : h ≤ 4 := by omega
    clear_value p q h f y
    interval_cases p <;> interval_cases q <;> interval_cases h <;>
      simp only [Nat.choose_two_right, sites] at hb key <;> omega
  · have h1 := range hx
    have h2 := range hy
    exact hd x hx y hy d (mem_filter.mpr ⟨hd', by omega⟩) e

/-- A proper word with at most four terminal positions below 546 gives one with at least 75
terminal positions. -/
theorem of_few_sites {d : Word} (hd : MixedPairCore.Proper 546 d) (hk : (terminal d).card ≤ 5) :
    ∃ e : Word, MixedPairCore.Proper 546 e ∧ terminal d ⊆ terminal e ∧ 75 ≤ (terminal e).card := by
  obtain ⟨Y, hY, hc, hs⟩ := insertions (terminal_bounds d) (mem_terminal d) (sf_terminal hd) hk
  obtain ⟨e, he, ht⟩ := grow hd subset_union_left (fun x hx => by
    rcases mem_union.mp hx with h | h
    · exact mem_Icc.mpr (terminal_bounds d x h)
    · exact (mem_free.mp (mem_filter.mp (hY h)).1).1) hs
  exact ⟨e, he, ht ▸ subset_union_left, ht ▸ hc⟩

/-- A proper word with at most four split pairs gives one with at least 75 terminal positions. -/
theorem of_four_splits {d : Word} (hd : MixedPairCore.Proper 546 d)
    (hk : (mixedLabels d).length ≤ 4) :
    ∃ e : Word, MixedPairCore.Proper 546 e ∧ terminal d ⊆ terminal e ∧ 75 ≤ (terminal e).card :=
  of_few_sites hd (by have : (terminal d).card ≤ (mixedLabels d).length + 1 := terminal_card_le_splits hd; omega)

end ClassicalSchur.TerminalFewSites546
