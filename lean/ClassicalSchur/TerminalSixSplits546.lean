/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalFewSites546

/-!
# At most six split pairs give 46 terminal positions

The high free sites of the terminal class form a graph, with an edge where the difference is a
terminal position. The graph has no triangle, and its smallest vertex has few neighbours. An
elementary induction gives 39 or 40 sites that can enter together. No search is used beyond
`TerminalFewSites546`, which covers at most four terminal positions below 546.

Source: `research/obstruction-closure-matrix/small-certificate/few-sites/README.md`.
-/

namespace ClassicalSchur.TerminalSixSplits546
open Finset TerminalInsert546 TerminalGrowth546 TerminalSaturation546 TerminalClosure546
open ObstructionClosure546 TerminalRotation546

/-- No two members of `Y` differ by a member of `D`. -/
private def Ind (D Y : Finset ℕ) : Prop := ∀ x ∈ Y, ∀ y ∈ Y, ∀ d ∈ D, x + d ≠ y

private def up (D F : Finset ℕ) (v : ℕ) : Finset ℕ := F.filter fun y => ∃ d ∈ D, v + d = y
private def down (D F : Finset ℕ) (v : ℕ) : Finset ℕ := F.filter fun y => ∃ d ∈ D, y + d = v

variable {D F : Finset ℕ}

private theorem neighbours (h0 : ∀ d ∈ D, 1 ≤ d) (hs : ∀ a ∈ D, ∀ b ∈ D, a + b ∉ D) (v : ℕ) :
    Ind D (up D F v ∪ down D F v) := by
  intro x hx y hy d hd e
  have pd := h0 d hd
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy <;>
    obtain ⟨-, a, ha, hxa⟩ := mem_filter.mp hx <;> obtain ⟨-, b, hb, hyb⟩ := mem_filter.mp hy <;>
    have pa := h0 a ha <;> have pb := h0 b hb
  · exact hs a ha d hd (by rwa [show a + d = b by omega])
  · omega
  · exact hs a ha b hb (by rwa [show a + b = d by omega])
  · exact hs d hd b hb (by rwa [show d + b = a by omega])

private theorem disj (h0 : ∀ d ∈ D, 1 ≤ d) (v : ℕ) : Disjoint (up D F v) (down D F v) := by
  refine disjoint_left.mpr fun x h1 h2 => ?_
  obtain ⟨-, a, ha, h1⟩ := mem_filter.mp h1
  obtain ⟨-, b, hb, h2⟩ := mem_filter.mp h2
  have := h0 a ha
  omega

/-- Adding `v` to a set that avoids its neighbours. -/
private theorem extend (h0 : ∀ d ∈ D, 1 ≤ d) {v : ℕ} (hv : v ∈ F) {Y N : Finset ℕ}
    (hN : up D F v ∪ down D F v ⊆ N) (hY : Y ⊆ F \ insert v N) (hi : Ind D Y) :
    insert v Y ⊆ F ∧ (insert v Y).card = Y.card + 1 ∧ Ind D (insert v Y) := by
  have out {y : ℕ} (hy : y ∈ Y) : y ∈ F ∧ y ≠ v ∧ y ∉ N := by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (hY hy)
    rw [mem_insert, not_or] at h2
    exact ⟨h1, h2⟩
  refine ⟨insert_subset hv fun y hy => (out hy).1,
    card_insert_of_notMem fun h => (out h).2.1 rfl, ?_⟩
  intro x hx y hy d hd e
  have pd := h0 d hd
  rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
  · omega
  · exact (out hy).2.2 (hN (mem_union_left _ (mem_filter.mpr ⟨(out hy).1, d, hd, hx ▸ e⟩)))
  · exact (out hx).2.2 (hN (mem_union_right _ (mem_filter.mpr ⟨(out hx).1, d, hd, hy ▸ e⟩)))
  · exact hi x hx y hy d hd e

private theorem left {v : ℕ} {N : Finset ℕ} : F.card ≤ (F \ insert v N).card + N.card + 1 := by
  have h1 := le_card_sdiff (insert v N) F
  have h2 := card_insert_le v N
  omega

/-- The degrees of the difference graph have an even sum. -/
private theorem even_degrees : ∑ v ∈ F, ((up D F v).card + (down D F v).card) =
    2 * ∑ v ∈ F, (up D F v).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := F)
    fun x y => ∃ d ∈ D, x + d = y
  have h : ∑ v ∈ F, (up D F v).card = ∑ v ∈ F, (down D F v).card := this
  rw [sum_add_distrib, ← h, two_mul]

/-- More than `bound j` sites contain `j + 1` that can enter together. -/
private def bound : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | n + 1 => bound n + n + 2

private theorem triangle (h0 : ∀ d ∈ D, 1 ≤ d) (hs : ∀ a ∈ D, ∀ b ∈ D, a + b ∉ D) :
    ∀ (j : ℕ) (F : Finset ℕ), bound j < F.card → ∃ Y ⊆ F, j < Y.card ∧ Ind D Y := by
  have small {j b : ℕ} {F : Finset ℕ} {v : ℕ} (hv : v ∈ F)
      (ih : ∀ F : Finset ℕ, b < F.card → ∃ Y ⊆ F, j < Y.card ∧ Ind D Y)
      (hc : b + (up D F v ∪ down D F v).card + 1 < F.card) :
      ∃ Y ⊆ F, j + 1 < Y.card ∧ Ind D Y := by
    have := left (F := F) (v := v) (N := up D F v ∪ down D F v)
    obtain ⟨Y, h1, h2, h3⟩ := ih (F \ insert v (up D F v ∪ down D F v)) (by omega)
    obtain ⟨h4, h5, h6⟩ := extend h0 hv (Subset.refl _) h1 h3
    exact ⟨_, h4, by omega, h6⟩
  have large {j : ℕ} {F : Finset ℕ} (v : ℕ) (hc : j < (up D F v ∪ down D F v).card) :
      ∃ Y ⊆ F, j < Y.card ∧ Ind D Y :=
    ⟨_, union_subset (filter_subset _ _) (filter_subset _ _), hc, neighbours h0 hs v⟩
  have step {j b : ℕ} (ih : ∀ F : Finset ℕ, b < F.card → ∃ Y ⊆ F, j < Y.card ∧ Ind D Y)
      (F : Finset ℕ) (hF : b + j + 2 < F.card) : ∃ Y ⊆ F, j + 1 < Y.card ∧ Ind D Y := by
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < F.card by omega)
    by_cases hc : j + 1 < (up D F v ∪ down D F v).card
    · exact large v hc
    · exact small hv ih (by omega)
  have b0 (F : Finset ℕ) (hF : 0 < F.card) : ∃ Y ⊆ F, 0 < Y.card ∧ Ind D Y := by
    obtain ⟨v, hv⟩ := card_pos.mp hF
    refine ⟨{v}, singleton_subset_iff.mpr hv, by simp, fun x hx y hy d hd e => ?_⟩
    have := h0 d hd
    rw [mem_singleton] at hx hy
    omega
  have b1 := step (j := 0) (b := 0) b0
  have b2 := step (j := 1) (b := 2) b1
  have b3 (F : Finset ℕ) (hF : 8 < F.card) : ∃ Y ⊆ F, 3 < Y.card ∧ Ind D Y := by
    by_cases h : ∃ v ∈ F, (up D F v ∪ down D F v).card ≠ 3
    · obtain ⟨v, hv, h⟩ := h
      by_cases hc : 3 < (up D F v ∪ down D F v).card
      · exact large v hc
      · exact small hv b2 (by omega)
    · push Not at h
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < F.card by omega)
      by_cases h9 : F.card = 9
      · have e := even_degrees (D := D) (F := F)
        rw [sum_congr rfl fun v hv => by
          rw [← card_union_of_disjoint (disj h0 v), h v hv], sum_const, h9, smul_eq_mul] at e
        omega
      · exact small hv b2 (by rw [h v hv]; omega)
  intro j
  induction j with
  | zero => exact b0
  | succ n ih =>
    match n, ih with
    | 0, _ => exact b1
    | 1, _ => exact b2
    | 2, _ => exact b3
    | n + 3, ih => exact fun F hF => step ih F (by simpa [bound] using hF)

/-- Taking the smallest site `i` times first. -/
private theorem greedy (h0 : ∀ d ∈ D, 1 ≤ d) (hs : ∀ a ∈ D, ∀ b ∈ D, a + b ∉ D) {p : ℕ}
    (hp : D.card ≤ p) (j : ℕ) : ∀ (i : ℕ) (F : Finset ℕ), bound j + i * (p + 1) < F.card →
      ∃ Y ⊆ F, j + i < Y.card ∧ Ind D Y := by
  intro i
  induction i with
  | zero => intro F hF; exact triangle h0 hs j F (by simpa using hF)
  | succ i ih =>
    intro F hF
    rw [Nat.succ_mul] at hF
    have ne : F.Nonempty := card_pos.mp (by omega)
    have hmin := min'_mem F ne
    set v := F.min' ne
    have hup : (up D F v).card ≤ p := by
      refine (card_le_card (t := D.image (v + ·)) fun y hy => ?_).trans (card_image_le.trans hp)
      obtain ⟨-, d, hd, e⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨d, hd, e⟩
    have hdown : down D F v = ∅ := filter_eq_empty_iff.mpr fun y hy ⟨d, hd, e⟩ => by
      have := min'_le F y hy
      have := h0 d hd
      omega
    have := left (F := F) (v := v) (N := up D F v)
    obtain ⟨Y, h1, h2, h3⟩ := ih (F \ insert v (up D F v)) (by omega)
    obtain ⟨h4, h5, h6⟩ := extend h0 hmin (by rw [hdown, union_empty]) h1 h3
    exact ⟨_, h4, by omega, h6⟩

/-- A sum-free set with 546 and at most six smaller members can grow to 46 members by
insertions above 273. -/
theorem insertions {S : Finset ℕ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 546) (h546 : 546 ∈ S) (hs : SF S)
    (hk : S.card ≤ 7) : ∃ Y ⊆ high S, 46 ≤ (S ∪ Y).card ∧ SF (S ∪ Y) := by
  classical
  by_cases h5 : S.card ≤ 5
  · obtain ⟨Y, h1, h2, h3⟩ := TerminalFewSites546.insertions hS h546 hs h5
    exact ⟨Y, h1, by omega, h3⟩
  have range {y : ℕ} (hy : y ∈ high S) : 274 ≤ y ∧ y ≤ 545 ∧ y ∉ S := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    obtain ⟨h3, h4, _⟩ := mem_free.mp h1
    have := (mem_Icc.mp h3).2
    have : y ≠ 546 := fun e => h4 (e ▸ h546)
    exact ⟨h2, by omega, h4⟩
  have enough {Y : Finset ℕ} {n : ℕ} (hY : Y ⊆ high S) (hn : n < Y.card)
      (hc : 45 ≤ S.card + n) (hd : ∀ x ∈ Y, ∀ y ∈ Y, ∀ d ∈ S, x + d ≠ y) :
      ∃ Y ⊆ high S, 46 ≤ (S ∪ Y).card ∧ SF (S ∪ Y) := by
    refine ⟨Y, hY, ?_, together hS hs hY hd⟩
    rw [card_union_of_disjoint (disjoint_right.mpr fun y hy => (range (hY hy)).2.2)]
    omega
  have sub (t : ℕ) : (∀ d ∈ S.filter (· ≤ t), 1 ≤ d) ∧
      ∀ a ∈ S.filter (· ≤ t), ∀ b ∈ S.filter (· ≤ t), a + b ∉ S.filter (· ≤ t) :=
    ⟨fun d hd => (hS d (mem_filter.mp hd).1).1, fun a ha b hb h =>
      hs a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (mem_filter.mp h).1⟩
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
  have hb := high_card hS h546 hs
  have hle : (S.filter (· ≤ 136)).card ≤ (S.filter (· ≤ 272)).card :=
    card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, by
      have := (mem_filter.mp hx).2; omega⟩
  -- all high free sites, with every low member as a possible difference
  have whole {p j i : ℕ} (hp : (S.filter (· ≤ 272)).card ≤ p) (hc : 45 ≤ S.card + (j + i))
      (hF : bound j + i * (p + 1) < (high S).card) :
      ∃ Y ⊆ high S, 46 ≤ (S ∪ Y).card ∧ SF (S ∪ Y) := by
    obtain ⟨Y, h1, h2, h3⟩ := greedy (sub 272).1 (sub 272).2 hp j i (high S) hF
    refine enough h1 h2 hc fun x hx y hy d hd e => ?_
    have := range (h1 hx)
    have := range (h1 hy)
    exact h3 x hx y hy d (mem_filter.mpr ⟨hd, by omega⟩) e
  -- one half of them, where all differences are at most 135
  have half (h2' : (S.filter (· ≤ 136)).card ≤ 2) (hc : 45 ≤ S.card + 38)
      (hF : 227 ≤ (high S).card) : ∃ Y ⊆ high S, 46 ≤ (S ∪ Y).card ∧ SF (S ∪ Y) := by
    have one {G : Finset ℕ} (hG : G ⊆ high S) (hd : ∀ x ∈ G, ∀ y ∈ G, y ≤ x + 135)
        (hc' : 113 < G.card) : ∃ Y ⊆ high S, 46 ≤ (S ∪ Y).card ∧ SF (S ∪ Y) := by
      obtain ⟨Y, h1, h2, h3⟩ := greedy (sub 136).1 (sub 136).2 h2' 2 36 G hc'
      refine enough (h1.trans hG) h2 hc fun x hx y hy d hd' e => ?_
      have := hd x (h1 hx) y (h1 hy)
      exact h3 x hx y hy d (mem_filter.mpr ⟨hd', by omega⟩) e
    have hc2 := card_filter_add_card_filter_not (s := high S) (· ≤ 409)
    by_cases h : 113 < ((high S).filter (· ≤ 409)).card
    · refine one (filter_subset _ _) (fun x hx y hy => ?_) h
      have := range (mem_filter.mp hx).1
      have := (mem_filter.mp hy).2
      omega
    · refine one (G := (high S).filter (¬ · ≤ 409)) (filter_subset _ _)
        (fun x hx y hy => ?_) (by omega)
      have := range (mem_filter.mp hy).1
      have := (mem_filter.mp hx).2
      omega
  have b4 : bound 4 = 13 := rfl
  have b5 : bound 5 = 19 := rfl
  have b6 : bound 6 = 26 := rfl
  set p := (S.filter (· ≤ 272)).card
  set q := ((S.erase 546).filter (273 < ·)).card
  set h := (S.filter (· ≤ 136)).card
  set f := (high S).card
  have hp : p ≤ 6 := by omega
  have hq : q ≤ 6 := by omega
  have hh : h ≤ 6 := by omega
  -- the number of free sites in the cases that occur
  have count : (p ≤ 4 → 188 < f) ∧ (p = 5 → 223 < f) ∧ (p = 6 → 227 ≤ f ∧ (3 ≤ h → 250 < f)) := by
    clear_value p q h f
    clear whole half
    interval_cases p <;> interval_cases q <;> interval_cases h <;>
      simp only [Nat.choose_two_right] at hb <;> omega
  by_cases p4 : p ≤ 4
  · exact whole (j := 4) (i := 35) p4 (by omega) (by rw [b4]; exact count.1 p4)
  by_cases p5 : p = 5
  · exact whole (j := 5) (i := 34) p5.le (by omega) (by rw [b5]; exact count.2.1 p5)
  have p6 : p = 6 := by omega
  by_cases h3 : 3 ≤ h
  · exact whole (j := 6) (i := 32) p6.le (by omega) (by rw [b6]; exact (count.2.2 p6).2 h3)
  · exact half (by omega) (by omega) (count.2.2 p6).1

/-- A proper word with at most six split pairs gives one with at least 46 terminal positions. -/
theorem of_six_splits {d : Word} (hd : MixedPairCore.Proper 546 d)
    (hk : (mixedLabels d).length ≤ 6) :
    ∃ e : Word, MixedPairCore.Proper 546 e ∧ terminal d ⊆ terminal e ∧ 46 ≤ (terminal e).card := by
  have : (terminal d).card ≤ (mixedLabels d).length + 1 := terminal_card_le_splits hd
  obtain ⟨Y, hY, hc, hs⟩ := insertions (terminal_bounds d) (mem_terminal d) (sf_terminal hd)
    (by omega)
  obtain ⟨e, he, ht⟩ := grow hd subset_union_left (fun x hx => by
    rcases mem_union.mp hx with h | h
    · exact mem_Icc.mpr (terminal_bounds d x h)
    · exact (mem_free.mp (mem_filter.mp (hY h)).1).1) hs
  exact ⟨e, he, ht ▸ subset_union_left, ht ▸ hc⟩

end ClassicalSchur.TerminalSixSplits546
