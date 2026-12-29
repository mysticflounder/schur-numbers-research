/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalExchangeTree546.K27
import ClassicalSchur.TerminalExchangeTree546.K28
import ClassicalSchur.TerminalExchangeTree546.K29
import ClassicalSchur.TerminalExchangeTree546.K30
import ClassicalSchur.TerminalExchangeTree546.K31
import ClassicalSchur.TerminalExchangeTree546.K32
import ClassicalSchur.TerminalGrowth546

/-!
# Terminal sites blocked in every other colour, for largest size 27 to 32

Let `K` be the largest size of the colour class of 546 in a proper six-colouring of `[1, 546]`.
Among the words that attain it, one with the largest sum of terminal positions has at least
18, 16, 14, 12, 9 or 2 loose terminal sites for `K = 27, ..., 32`. A loose site `x` can be
exchanged for one larger site or for two sites. After each such exchange, every
colouring of the other sites in five sum-free classes blocks `x` in all five.

Source: `research/obstruction-closure-matrix/small-certificate/exchange/README.md`.
-/

namespace ClassicalSchur.TerminalExchangeWords546
open Finset TerminalInsert546 TerminalGrowth546 TerminalSaturation546 TerminalExchange546
open TerminalExchangeTree546 TerminalClosure546 ObstructionClosure546

/-- An inclusion-maximal sum-free subset of `[1, 546]` with 546 in it. -/
structure Maximal (S : Finset ℕ) : Prop where
  mem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 546
  top : 546 ∈ S
  sf : SF S
  max : ∀ z, 1 ≤ z → z ≤ 546 → z ∉ S → ¬ SF (insert z S)

open scoped Classical in
/-- The sites below 546 that have a witness. -/
noncomputable def looseSites (S : Finset ℕ) : Finset ℕ := (S.erase 546).filter (Loose S)

/-- The least number of loose sites shown for a class of `K` sites. -/
def least : ℕ → ℕ
  | 27 => 18
  | 28 => 16
  | 29 => 14
  | 30 => 12
  | 31 => 9
  | 32 => 2
  | _ => 0

private theorem at_least {S : Finset ℕ} (h : Maximal S) {n : ℕ} (hn : n ≤ (S.erase 546).card)
    (hc : ∀ J, Marked S J → J.card = n → False) : n + 1 ≤ (looseSites S).card := by
  classical
  by_contra hlt
  obtain ⟨J, h1, h2, h3⟩ := exists_subsuperset_card_eq
    (show looseSites S ⊆ S.erase 546 from filter_subset _ _) (by omega) hn
  exact hc J ⟨h.mem, h.top, h.sf, h.max, h2, fun x hx hl => h1 (mem_filter.mpr ⟨hx, hl⟩)⟩ h3

/-- The bound for sets. No colouring is involved. -/
theorem loose_card {S : Finset ℕ} (h : Maximal S) : least S.card ≤ (looseSites S).card := by
  have hA := card_erase_of_mem h.top
  unfold least
  split
  · next k => exact at_least h (n := 17) (by omega) fun _ hJ hn => K27.closed hJ (by omega) hn
  · next k => exact at_least h (n := 15) (by omega) fun _ hJ hn => K28.closed hJ (by omega) hn
  · next k => exact at_least h (n := 13) (by omega) fun _ hJ hn => K29.closed hJ (by omega) hn
  · next k => exact at_least h (n := 11) (by omega) fun _ hJ hn => K30.closed hJ (by omega) hn
  · next k => exact at_least h (n := 8) (by omega) fun _ hJ hn => K31.closed hJ (by omega) hn
  · next k => exact at_least h (n := 1) (by omega) fun _ hJ hn => K32.closed hJ (by omega) hn
  · exact Nat.zero_le _

/-- The sites of colour `i` outside `B`. -/
def classOutside (B : Finset ℕ) (c : Word) (i : Fin 6) : Finset ℕ :=
  (Icc 1 546 \ B).filter fun z => c z = i

/-- Give `T` the terminal colour `t`, the site `x` colour `i`, and keep `c` elsewhere. -/
private def recolour (T : Finset ℕ) (t i : Fin 6) (x : ℕ) (c : Word) : Word :=
  fun z => if z ∈ T then t else if z = x then i else c z

private theorem recolour_proper {S Y : Finset ℕ} {t i : Fin 6} {x : ℕ} {c : Word} (hit : i ≠ t)
    (hT : SF (S.erase x ∪ Y)) (ht : ∀ z ∈ Icc 1 546 \ (S ∪ Y), c z ≠ t)
    (hc : ∀ j, j ≠ t → SF (classOutside (S ∪ Y) c j))
    (hi : SF (insert x (classOutside (S ∪ Y) c i))) :
    MixedPairCore.Proper 546 (recolour (S.erase x ∪ Y) t i x c) := by
  have out {z : ℕ} (h1 : 1 ≤ z) (h2 : z ≤ 546) (hz : z ∉ S.erase x ∪ Y) (hx : z ≠ x) :
      z ∈ Icc 1 546 \ (S ∪ Y) := by
    simp only [mem_union, mem_erase, not_or, not_and] at hz
    simp only [mem_sdiff, mem_Icc, mem_union, not_or]
    exact ⟨⟨h1, h2⟩, hz.1 hx, hz.2⟩
  have inT {z : ℕ} (h1 : 1 ≤ z) (h2 : z ≤ 546)
      (h : recolour (S.erase x ∪ Y) t i x c z = t) : z ∈ S.erase x ∪ Y := by
    by_contra hz
    unfold recolour at h
    rw [ite_eq_right hz] at h
    split at h
    · exact hit h
    · next hx => exact ht z (out h1 h2 hz hx) h
  have inC {z : ℕ} {j : Fin 6} (hj : j ≠ t) (h1 : 1 ≤ z) (h2 : z ≤ 546)
      (h : recolour (S.erase x ∪ Y) t i x c z = j) :
      (z = x ∧ j = i) ∨ z ∈ classOutside (S ∪ Y) c j := by
    unfold recolour at h
    split at h
    · exact (hj h.symm).elim
    · next hz =>
      split at h
      · next hx => exact Or.inl ⟨hx, h.symm⟩
      · next hx => exact Or.inr (mem_filter.mpr ⟨out h1 h2 hz hx, h⟩)
  intro a b ha hb hab ⟨e1, e2⟩
  by_cases hj : recolour (S.erase x ∪ Y) t i x c b = t
  · exact hT a (inT ha (by omega) (e1.trans hj)) b (inT hb (by omega) hj)
      (inT (by omega) hab (e2.symm.trans hj))
  · have ca := inC hj ha (by omega) e1
    have cb := inC hj hb (by omega) rfl
    have cs := inC hj (by omega : 1 ≤ a + b) hab e2.symm
    by_cases hji : recolour (S.erase x ∪ Y) t i x c b = i
    · rw [hji] at ca cb cs
      have up {z : ℕ} (h : (z = x ∧ i = i) ∨ z ∈ classOutside (S ∪ Y) c i) :
          z ∈ insert x (classOutside (S ∪ Y) c i) :=
        mem_insert.mpr (h.imp_left And.left)
      exact hi a (up ca) b (up cb) (up cs)
    · exact hc _ hj a (ca.resolve_left fun k => hji k.2) b (cb.resolve_left fun k => hji k.2)
        (cs.resolve_left fun k => hji k.2)

/-- If `K` is the largest number of terminal positions in a proper word and some word attains it,
then some word attaining it has at least `least K` loose terminal sites. Each of them is blocked
in the five other classes of the word. After each exchange at a loose site `x` every colouring
of the remaining sites in five sum-free classes also blocks `x` in all five. -/
theorem blocked_sites {K : ℕ}
    (hK : ∀ e : Word, MixedPairCore.Proper 546 e → (terminal e).card ≤ K)
    (hex : ∃ e : Word, MixedPairCore.Proper 546 e ∧ (terminal e).card = K) :
    ∃ d : Word, MixedPairCore.Proper 546 d ∧ (terminal d).card = K ∧
      least K ≤ (looseSites (terminal d)).card ∧
      (∀ x ∈ looseSites (terminal d), ∀ i, i ≠ d 546 →
        ¬ SF (insert x (classOutside (terminal d) d i))) ∧
      ∀ x ∈ looseSites (terminal d), ∀ Y, Witness (terminal d) x Y → ∀ c : Word,
        (∀ z ∈ Icc 1 546 \ (terminal d ∪ Y), c z ≠ d 546) →
        (∀ i, i ≠ d 546 → SF (classOutside (terminal d ∪ Y) c i)) →
        ∀ i, i ≠ d 546 → ¬ SF (insert x (classOutside (terminal d ∪ Y) c i)) := by
  classical
  obtain ⟨e, he, hec⟩ := hex
  let F := (Icc 1 546).powerset.filter fun B =>
    B.card = K ∧ ∃ d : Word, MixedPairCore.Proper 546 d ∧ terminal d = B
  have sub (d : Word) : terminal d ⊆ Icc 1 546 := fun x hx => (mem_filter.mp hx).1
  have hF (d : Word) (hd : MixedPairCore.Proper 546 d) (hc : (terminal d).card = K) :
      terminal d ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (sub d), hc, d, hd, rfl⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image F (fun B => ∑ x ∈ B, x) ⟨_, hF e he hec⟩
  obtain ⟨_, hSK, d, hd, rfl⟩ := mem_filter.mp hS
  have M : Maximal (terminal d) := by
    refine ⟨fun x hx => mem_Icc.mp (sub d hx), mem_terminal d, sf_terminal hd, ?_⟩
    intro z h1 h2 hz hs
    obtain ⟨f, hf, hfe⟩ := grow hd (subset_insert z _)
      (insert_subset (mem_Icc.mpr ⟨h1, h2⟩) (sub d)) hs
    have := hK f hf
    rw [hfe, card_insert_of_notMem hz] at this
    omega
  suffices main : ∀ x ∈ looseSites (terminal d), ∀ Y, Witness (terminal d) x Y → ∀ c : Word,
      (∀ z ∈ Icc 1 546 \ (terminal d ∪ Y), c z ≠ d 546) →
      (∀ i, i ≠ d 546 → SF (classOutside (terminal d ∪ Y) c i)) →
      ∀ i, i ≠ d 546 → ¬ SF (insert x (classOutside (terminal d ∪ Y) c i)) by
    refine ⟨d, hd, hSK, hSK ▸ loose_card M, ?_, main⟩
    intro x hx i hi hs
    obtain ⟨Y, hY⟩ := (mem_filter.mp hx).2
    have up : insert x (classOutside (terminal d ∪ Y) d i) ⊆
        insert x (classOutside (terminal d) d i) :=
      insert_subset_insert _ (filter_subset_filter _ (sdiff_subset_sdiff subset_rfl
        subset_union_left))
    refine main x hx Y hY d (fun z hz h => ?_) (fun j _ a ha b hb hab => ?_) i hi
      fun a ha b hb hab => hs a (up ha) b (up hb) (up hab)
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
      exact h2 (mem_union_left _ (mem_filter.mpr ⟨h1, h⟩))
    · obtain ⟨a1, a2⟩ := mem_filter.mp ha
      obtain ⟨b1, b2⟩ := mem_filter.mp hb
      obtain ⟨c1, c2⟩ := mem_filter.mp hab
      exact hd a b (mem_Icc.mp (mem_sdiff.mp a1).1).1 (mem_Icc.mp (mem_sdiff.mp b1).1).1
        (mem_Icc.mp (mem_sdiff.mp c1).1).2 ⟨a2.trans b2.symm, b2.trans c2.symm⟩
  intro x hx Y hY c ht hc i hi hs
  obtain ⟨hx, _⟩ := mem_filter.mp hx
  obtain ⟨hxne, hxS⟩ := mem_erase.mp hx
  obtain ⟨hYI, hYS, hsf, hkind⟩ := hY
  have hp := recolour_proper hi hsf ht hc hs
  set T := (terminal d).erase x ∪ Y
  set f := recolour T (d 546) i x c
  have f546 : f 546 = d 546 :=
    ite_eq_left (mem_union_left _ (mem_erase.mpr ⟨Ne.symm hxne, mem_terminal d⟩))
  have hTI : T ⊆ Icc 1 546 := union_subset ((erase_subset _ _).trans (sub d)) hYI
  have hf : terminal f = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨h1, h2⟩ := mem_filter.mp hz
      rw [f546] at h2
      by_contra hzT
      change (if z ∈ T then d 546 else if z = x then i else c z) = d 546 at h2
      rw [ite_eq_right hzT] at h2
      split at h2
      · exact hi h2
      · next hzx =>
        refine ht z ?_ h2
        simp only [T, mem_union, mem_erase, not_or, not_and] at hzT
        simp only [mem_sdiff, mem_union, not_or]
        exact ⟨h1, hzT.1 hzx, hzT.2⟩
    · intro hz
      exact mem_filter.mpr ⟨hTI hz, (ite_eq_left hz).trans f546.symm⟩
  have dis : Disjoint ((terminal d).erase x) Y :=
    (hYS.mono_right (erase_subset _ _)).symm
  have hcard : T.card = K - 1 + Y.card := by
    rw [card_union_of_disjoint dis, card_erase_of_mem hxS, hSK]
  have hpos : 0 < K := hSK ▸ card_pos.mpr ⟨x, hxS⟩
  have hle := hK f hp
  rw [hf, hcard] at hle
  rcases hkind with ⟨y, hxy, rfl⟩ | h2
  · rw [card_singleton] at hcard
    have := hmax _ (hF f hp (by rw [hf, hcard]; omega))
    have hsum := add_sum_erase (terminal d) (fun x => x) hxS
    rw [hf, sum_union dis, sum_singleton] at this
    omega
  · omega

end ClassicalSchur.TerminalExchangeWords546
