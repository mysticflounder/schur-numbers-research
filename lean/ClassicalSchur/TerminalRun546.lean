/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalSound546

/-!
# Soundness of repeat tokens and of a whole run

Continues `TerminalSound546`. A block of cells yields an increasing sequence
within known bounds, so the rank-distance test of `TerminalRepeats546` applies.
-/

namespace ClassicalSchur.TerminalRun546
open Finset TerminalChecker546 TerminalTables546 TerminalInequality546 TerminalData546
open TerminalSound546 TerminalRepeats546
open TerminalTokens546 (lowPairs lowRep)

/-! ### An increasing sequence for a block -/

private theorem lows_succ (a m : ℕ) : lows a (m + 1) = a :: lows (a + 1) m := by
  unfold lows
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  exact List.map_congr_left fun j _ => by simp only [Function.comp_apply]; omega

private theorem highs_succ (b m : ℕ) (h : m < b + 1) :
    highs b (m + 1) = (b - m) :: highs b m := by
  unfold highs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · omega
  · exact List.map_congr_left fun j _ => by simp only [Function.comp_apply]; omega

private theorem lows_le (X : List ℕ) : ∀ a : ℕ, X.Pairwise (· < ·) → (∀ x ∈ X, a ≤ x) →
    List.Forall₂ (· ≤ ·) (lows a X.length) X := by
  induction X with
  | nil => intro a _ _; exact List.Forall₂.nil
  | cons x t ih =>
    intro a hp h
    rw [List.length_cons, lows_succ]
    have hp := List.pairwise_cons.mp hp
    have hx := h x (by simp)
    exact List.Forall₂.cons hx (ih _ hp.2 fun y hy => by have := hp.1 y hy; omega)

private theorem room (X : List ℕ) (b : ℕ) : X.Pairwise (· < ·) → (∀ x ∈ X, x ≤ b) →
    X.length ≤ b + 1 ∧ ∀ y, (∀ x ∈ X, y < x) → y ≤ b → y + X.length ≤ b := by
  induction X with
  | nil => intro _ _; exact ⟨Nat.zero_le _, fun y _ h => h⟩
  | cons x t ih =>
    intro hp h
    have hp := List.pairwise_cons.mp hp
    have i := (ih hp.2 fun y hy => h y (by simp [hy])).2 x hp.1 (h x (by simp))
    rw [List.length_cons]
    refine ⟨by omega, fun y hy _ => ?_⟩
    have := hy x (by simp)
    omega

private theorem le_highs (X : List ℕ) (b : ℕ) : X.Pairwise (· < ·) → (∀ x ∈ X, x ≤ b) →
    List.Forall₂ (· ≤ ·) X (highs b X.length) := by
  induction X with
  | nil => intro _ _; exact List.Forall₂.nil
  | cons x t ih =>
    intro hp h
    have hp := List.pairwise_cons.mp hp
    have ht : ∀ y ∈ t, y ≤ b := fun y hy => h y (by simp [hy])
    have i := (room t b hp.2 ht).2 x hp.1 (h x (by simp))
    rw [List.length_cons, highs_succ _ _ (by omega)]
    exact List.Forall₂.cons (by omega) (ih hp.2 ht)

private theorem listed (F : Finset ℕ) :
    ∃ X : List ℕ, X.Pairwise (· < ·) ∧ (∀ x, x ∈ X ↔ x ∈ F) ∧ X.length = F.card := by
  induction F using Finset.induction_on_min with
  | empty => exact ⟨[], List.Pairwise.nil, by simp, rfl⟩
  | insert a s ha ih =>
    obtain ⟨X, h1, h2, h3⟩ := ih
    refine ⟨a :: X, List.pairwise_cons.mpr ⟨fun x hx => ha x ((h2 x).mp hx), h1⟩, ?_, ?_⟩
    · intro x
      rw [List.mem_cons, mem_insert, h2]
    · rw [List.length_cons, h3, card_insert_of_notMem fun h => lt_irrefl _ (ha a h)]

private theorem sequence (T : List ℕ) (S : List ℕ) : ∀ A : Finset ℕ, Part A (S ++ T) →
    ∃ X : List ℕ, X.Pairwise (· < ·) ∧ (∀ x ∈ X, x ∈ A ∧ ∃ c ∈ S, x ≤ hi (cid c)) ∧
      X.length = total S ∧ List.Forall₂ (· ≤ ·) (blockLows S) X ∧
      List.Forall₂ (· ≤ ·) X (blockHighs S) := by
  induction S with
  | nil =>
    intro A _
    exact ⟨[], List.Pairwise.nil, by simp, rfl, List.Forall₂.nil, List.Forall₂.nil⟩
  | cons c t ih =>
    intro A h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨X, x1, x2, x3, x4, x5⟩ := ih _ h6
    obtain ⟨Y, y1, y2, y3⟩ := listed (A.filter fun x => x ≤ hi (cid c))
    rw [h5] at y3
    have ym (y : ℕ) (hy : y ∈ Y) := mem_filter.mp ((y2 y).mp hy)
    refine ⟨Y ++ X, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.pairwise_append.mpr ⟨y1, x1, fun y hy x hx => ?_⟩
      have a := (ym y hy).2
      have b := (mem_filter.mp (x2 x hx).1).2
      omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨(ym x hx).1, c, by simp, (ym x hx).2⟩
      · obtain ⟨a, d, hd, b⟩ := x2 x hx
        exact ⟨(mem_filter.mp a).1, d, by simp [hd], b⟩
    · rw [List.length_append, y3, x3]
      simp [TerminalChecker546.total]
    · unfold blockLows
      rw [List.flatMap_cons]
      refine List.rel_append ?_ x4
      rw [← y3]
      exact lows_le Y _ y1 fun y hy => h4 y (ym y hy).1
    · unfold blockHighs
      rw [List.flatMap_cons]
      refine List.rel_append ?_ x5
      rw [← y3]
      exact le_highs Y _ y1 fun y hy => (ym y hy).2

private theorem last_max (T : List ℕ) (t : List ℕ) : ∀ (c : ℕ) (A : Finset ℕ),
    Part A (c :: t ++ T) → ∀ d ∈ c :: t, hi (cid d) ≤ hi (cid (t.getLastD c)) := by
  induction t with
  | nil => intro c A _ d hd; rw [List.mem_singleton.mp hd]; exact le_rfl
  | cons e t ih =>
    intro c A h d hd
    rw [List.getLastD_cons]
    have i := ih e _ h.2.2.2.2.2
    rcases List.mem_cons.mp hd with rfl | hd
    · have a := h.2.2.1 e (by simp)
      have v := part_valid h e (by simp)
      have b := cell_ok v.1 v.2
      have := i e (by simp)
      omega
    · exact i d hd

private theorem part_drop (p : ℕ) : ∀ (L : List ℕ) (A : Finset ℕ), Part A L →
    ∃ A' ⊆ A, Part A' (L.drop p) := by
  induction p with
  | zero => intro L A h; exact ⟨A, subset_rfl, h⟩
  | succ p ih =>
    intro L A h
    cases L with
    | nil => exact ⟨A, subset_rfl, h⟩
    | cons c t =>
      obtain ⟨A', h1, h2⟩ := ih t _ h.2.2.2.2.2
      exact ⟨A', h1.trans (filter_subset _ _), h2⟩

/-! ### The arithmetic test -/

private theorem gapSum_eq (r m : ℕ) (Z : List (ℕ × ℕ)) : ∀ t, gapSum r m Z t =
    ∑ i ∈ range Z.length, ((Z.getD i (0, 0)).2 - (Z.getD i (0, 0)).1) *
      (min r (m - (t + i + 1)) - (t + i)) := by
  induction Z with
  | nil => intro t; rfl
  | cons p Z ih =>
    intro t
    change (p.2 - p.1) * (min r (m - (t + 1)) - t) + gapSum r m Z (t + 1) = _
    rw [ih, List.length_cons, sum_range_succ', add_comm]
    refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) ?_
    · rw [List.getD_cons_succ, show t + 1 + i = t + (i + 1) by omega]
    · simp only [List.getD_cons_zero, Nat.add_zero]

private theorem span_eq (a b : ℕ → ℕ) (m r : ℕ) : span a b m r =
    ∑ t ∈ range m, (b (m - 1 - t) - a t) * (min r (m - (t + 1)) - t) := by
  unfold span
  have h (l : ℕ) : ∑ t ∈ range (min l (m - l)), (b (m - 1 - t) - a t) =
      ∑ t ∈ range m, if t < l ∧ t < m - l then b (m - 1 - t) - a t else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_range, mem_filter]
    omega
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [show (Icc 1 r).filter (fun l => t < l ∧ t < m - l) =
    Icc (t + 1) (min r (m - (t + 1))) by
      ext l
      simp only [mem_filter, mem_Icc]
      omega, Nat.card_Icc]
  omega

private theorem close_eq {m r : ℕ} (h : r ≤ m) : close m r = r * m - r * (r + 1) / 2 := by
  have key : 2 * close m r + r * (r + 1) = 2 * (r * m) := by
    unfold close
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_Icc_succ_top (by omega)]
      have := ih (by omega)
      obtain ⟨u, rfl⟩ : ∃ u, m = r + 1 + u := ⟨m - (r + 1), by omega⟩
      rw [Nat.add_sub_cancel_left]
      nlinarith
  omega

theorem test_sound {S X : List ℕ} {r s : ℕ} (hX : X.Pairwise (· < ·))
    (hlen : X.length = total S) (ha : List.Forall₂ (· ≤ ·) (blockLows S) X)
    (hb : List.Forall₂ (· ≤ ·) X (blockHighs S)) (h : repeatTest S r s = true) :
    s ≤ excess X.toFinset := by
  simp only [repeatTest, force_eq] at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr, h⟩ := h
  have hr : r < total S := Nat.le_of_ble_eq_true hr
  have h : gapSum r (total S) ((blockLows S).zip (blockHighs S).reverse) 0 <
      tri (r * total S - r * (r + 1) / 2 - s * (s - 1)) +
        (r * total S - r * (r + 1) / 2) := Nat.le_of_ble_eq_true h
  have la : (blockLows S).length = total S := ha.length_eq.trans hlen
  have lb : (blockHighs S).length = total S := hb.length_eq.symm.trans hlen
  rw [← close_eq hr.le] at h
  refine le_excess X.toFinset (fun t => X.getD t 0) (fun t => (blockLows S).getD t 0)
    (fun t => (blockHighs S).getD t 0) (total S) r s hr ?_ ?_ ?_ ?_ ?_
  · intro i j hij hj
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp hX i j _ _ hij
  · intro i hi
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · intro t ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact (List.forall₂_iff_get.mp ha).2 t (by omega) (by omega)
  · intro t ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact (List.forall₂_iff_get.mp hb).2 t (by omega) (by omega)
  · rw [span_eq, sum_range_id]
    refine lt_of_eq_of_lt ?_ h
    rw [gapSum_eq, List.length_zip, List.length_reverse, la, lb, min_self]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.mp ht
    rw [Nat.zero_add, List.getD_eq_getElem _ (0, 0)
      (by rw [List.length_zip, List.length_reverse]; omega), List.getElem_zip,
      List.getElem_reverse, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]
    simp only [lb]

private theorem excess_weight {A T : Finset ℕ} (hA : Good A) (hT : T ⊆ A) {a b v : ℕ}
    (hb : b ≤ 272) (h : ∀ x ∈ T, a ≤ x ∧ x ≤ b)
    (hv : ∀ z, 2 * a ≤ z → z ≤ 2 * b → v ≤ 8 * wt z) :
    excess T * v ≤ 8 * repeats A wt := by
  have hz : ∀ z ∈ (lePairs T).image fun p => p.1 + p.2,
      2 * a ≤ z ∧ z ≤ 2 * b ∧ 1 ≤ z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    have hp := mem_product.mp (mem_filter.mp hp).1
    have h1 := h _ hp.1
    have h2 := h _ hp.2
    have h3 := hA.mem _ (hT hp.1)
    omega
  unfold excess repeats
  rw [sum_mul, mul_sum]
  refine le_trans (sum_le_sum fun z hz' => ?_) (sum_le_sum_of_subset (f := fun z =>
    8 * ((lowRep A z - 1) * wt z)) fun z hz' => mem_Icc.mpr ?_)
  · have h1 : rep T z ≤ lowRep A z := by
      refine card_le_card fun p hp => ?_
      simp only [lePairs, lowPairs, mem_filter, mem_product] at hp ⊢
      have := h _ hp.1.1.2
      exact ⟨⟨⟨hT hp.1.1.1, hT hp.1.1.2⟩, hp.1.2, by omega⟩, hp.2⟩
    have h2 := hv z (hz z hz').1 (hz z hz').2.1
    calc (rep T z - 1) * v ≤ (lowRep A z - 1) * (8 * wt z) :=
          Nat.mul_le_mul (by omega) h2
      _ = _ := by ring
  · have := hz z hz'
    omega

theorem repeat_sound {A : Finset ℕ} (hA : Good A) {L : List ℕ} (h : Part A L)
    {p n c r s : ℕ} {t : List ℕ} (hS : (L.drop p).take n = c :: t)
    (h1 : hi (cid (t.getLastD c)) ≤ 272) (h2 : repeatTest (c :: t) r s = true) :
    s * blockWeight (cid c) (cid (t.getLastD c)) ≤ 8 * repeats A wt := by
  obtain ⟨A', hA', h'⟩ := part_drop p L A h
  rw [← List.take_append_drop n (L.drop p), hS] at h'
  obtain ⟨X, x1, x2, x3, x4, x5⟩ := sequence _ _ _ h'
  have hs := test_sound x1 x3 x4 x5 h2
  have vc := part_valid h' c (by simp)
  have kc := cell_ok vc.1 vc.2
  have mc := last_max _ _ _ _ h' c (by simp)
  refine (Nat.mul_le_mul_right _ hs).trans (excess_weight hA (a := lo (cid c)) (b :=
    hi (cid (t.getLastD c))) (fun x hx => hA' (x2 x (List.mem_toFinset.mp hx)).1) h1 ?_ ?_)
  · intro x hx
    obtain ⟨a, d, hd, b⟩ := x2 x (List.mem_toFinset.mp hx)
    exact ⟨h'.2.2.2.1 x a, b.trans (last_max _ _ _ _ h' d hd)⟩
  · intro z hz hz'
    exact block_ok kc.1 (by omega) (by omega) h1 hz hz'

/-! ### Runs -/

/-- Some state of the stack describes `A`. -/
def Live (A : Finset ℕ) (st : List State) : Prop :=
  ∃ s ∈ st, Part A s.1 ∧ s.2 ≤ 8 * repeats A wt

private theorem live_cons {A : Finset ℕ} {s : State} {st : List State} :
    Live A (s :: st) ↔ (Part A s.1 ∧ s.2 ≤ 8 * repeats A wt) ∨ Live A st := by
  simp [Live]

private theorem live_cond {A : Finset ℕ} {p : Bool} {s t : List State}
    (hs : p = true → Live A s) (ht : Live A t) : Live A (cond p s t) := by
  cases p
  · exact ht
  · exact hs rfl

theorem step_sound {A : Finset ℕ} (hA : Good A) {x : ℕ} {L : List ℕ} {ch : ℕ}
    {rest : List State} (h : Live A ((L, ch) :: rest)) : Live A (step x L ch rest) := by
  unfold step
  simp only [force_eq, forceList_eq]
  rcases live_cons.mp h with ⟨hL, hch⟩ | hrest
  · have pk := price_sound hA hL hch
    refine live_cond (fun _ => live_cond (fun k => ?_) h)
      (live_cond (fun _ => live_cond (fun k => ?_) h) (live_cond (fun _ => ?_) ?_))
    · cases hg : Nat.beq (Nat.div x 4) 0 <;> rw [hg] at k
      · exact absurd (pk.2.symm.trans k) Bool.false_ne_true
      · exact absurd (pk.1.symm.trans k) Bool.false_ne_true
    · exact absurd ((window_sound hA hL _ _).symm.trans k) Bool.false_ne_true
    · cases hd : L.drop (Nat.div x 4) with
      | nil => exact h
      | cons c suf =>
        refine live_cond (fun hi => ?_) h
        have hL' := hL
        rw [← List.take_append_drop (Nat.div x 4) L, hd] at hL'
        obtain ⟨k, k1, k2, k3⟩ := child_sound (Nat.le_of_ble_eq_true hi) _ _ hL'
        refine ⟨(_, ch), ?_, k3, hch⟩
        simp only [children, force_eq]
        refine List.mem_append_left _ (List.mem_map.mpr
          ⟨k - (cnt c - half (cid c)), List.mem_range.mpr ?_, ?_⟩)
        · change _ < min (cnt c) (half (cid c)) + 1 - (cnt c - half (cid c))
          omega
        · change (child _ _ _ _ (cnt c - half (cid c) + _), ch) = _
          rw [show cnt c - half (cid c) + (k - (cnt c - half (cid c))) = k by omega]
          rfl
    · cases hS : (L.drop (Nat.mod (Nat.div x 4) 32)).take
          (Nat.mod (Nat.div (Nat.div x 4) 32) 32) with
      | nil => exact h
      | cons c t =>
        refine live_cond (fun hc => ?_) h
        rw [Bool.and_eq_true] at hc
        exact live_cons.mpr (Or.inl ⟨hL,
          repeat_sound hA hL hS (Nat.le_of_ble_eq_true hc.1) hc.2⟩)
  · have cons (s : State) : Live A (s :: rest) := live_cons.mpr (Or.inr hrest)
    refine live_cond (fun _ => live_cond (fun _ => hrest) h)
      (live_cond (fun _ => live_cond (fun _ => hrest) h) (live_cond (fun _ => ?_) ?_))
    · cases L.drop (Nat.div x 4) with
      | nil => exact h
      | cons c suf =>
        refine live_cond (fun _ => ?_) h
        obtain ⟨s, hs, h⟩ := hrest
        exact ⟨s, by simp only [children, force_eq]; exact List.mem_append_right _ hs, h⟩
    · cases (L.drop (Nat.mod (Nat.div x 4) 32)).take
          (Nat.mod (Nat.div (Nat.div x 4) 32) 32) with
      | nil => exact h
      | cons c t => exact live_cond (fun _ => cons _) h

theorem run_sound {A : Finset ℕ} (hA : Good A) (fuel : ℕ) : ∀ (t : ℕ) (st : List State),
    Live A st → Live A (run fuel t st) := by
  induction fuel with
  | zero => intro t st h; exact h
  | succ n ih =>
    intro t st h
    cases st with
    | nil => obtain ⟨s, hs, _⟩ := h; simp at hs
    | cons s rest =>
      change Live A (forceList s.1 fun L => force s.2 fun ch =>
        force (Nat.shiftRight t 24) fun t' =>
          run n t' (step (Nat.mod t 16777216) L ch rest))
      simp only [forceList_eq, force_eq]
      exact ih _ _ (step_sound hA h)

theorem eqList_spec : ∀ s t : List ℕ, eqList s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    have h : (Nat.beq a b && eqList s t) = true := h
    rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqList_spec s t h.2]
  | [], _ :: _, h => by simp [eqList] at h
  | _ :: _, [], h => by simp [eqList] at h

theorem eqStack_spec : ∀ s t : List State, eqStack s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    have h : ((eqList a.1 b.1 && Nat.beq a.2 b.2) && eqStack s t) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [eqStack_spec s t h.2, Prod.ext (eqList_spec _ _ h.1.1) (Nat.eq_of_beq_eq_true h.1.2)]
  | [], _ :: _, h => by simp [eqStack] at h
  | _ :: _, [], h => by simp [eqStack] at h

theorem shard_sound {A : Finset ℕ} (hA : Good A) {fuel tokens : ℕ} {s t : List State}
    (h : shard fuel tokens s t = true) (hs : Live A s) : Live A t :=
  eqStack_spec _ _ h ▸ run_sound hA fuel tokens s hs

end ClassicalSchur.TerminalRun546
