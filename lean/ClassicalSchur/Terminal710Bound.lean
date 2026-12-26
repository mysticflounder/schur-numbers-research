/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Terminal710Fits
import ClassicalSchur.Terminal710Point

/-!
# Summing the pointwise bounds for a terminal cover

Give each point its single-site contribution and its double. Each
strict pair contributes one sum and one positive difference. Allowing
all sums, even those omitted by the cover, only increases the total.
Splitting off one cell partitions the strict pairs into two internal
parts and the cross product, without an ordering assumption on cells.
-/

namespace ClassicalSchur.Terminal710

open Finset TerminalTokens546

private def onePrice (p m x : ℕ) : ℕ :=
  price p m x + price p m (546 - x) +
  (if x % 2 = 0 then price p m (x / 2) else 0) + price p m (x + x)

private def pairPrice (p m x y : ℕ) : ℕ :=
  price p m (x + y) + price p m (Nat.dist x y)

private def totalPrice (p m : ℕ) (A : Finset ℕ) : ℕ :=
  (∑ x ∈ A, onePrice p m x) +
  ∑ q ∈ ltPairs A, pairPrice p m q.1 q.2

private theorem sums_le (A : Finset ℕ) (w : ℕ → ℕ) :
    (∑ q ∈ lowPairs A, w (q.1 + q.2)) + (∑ q ∈ highPairs A, w (q.1 + q.2)) ≤
      (∑ x ∈ A, w (x + x)) + ∑ q ∈ ltPairs A, w (q.1 + q.2) := by
  have d : Disjoint (lowPairs A) (highPairs A) := by
    rw [disjoint_left]
    intro q hl hh
    exact (mem_filter.mp hl).2.2.not_gt (mem_filter.mp hh).2.2.1
  have e : Disjoint A.diag (ltPairs A) := by
    rw [disjoint_left]
    intro q hd ht
    exact (mem_filter.mp ht).2.ne (mem_diag.mp hd).2
  have sub : lowPairs A ∪ highPairs A ⊆ A.diag ∪ ltPairs A := by
    intro q h
    rw [mem_union, mem_diag, ltPairs, mem_filter, mem_product]
    rcases mem_union.mp h with hl | hh
    · obtain ⟨hp, hle, _⟩ := mem_filter.mp hl
      rcases hle.eq_or_lt with he | ht
      · exact Or.inl ⟨(mem_product.mp hp).1, he⟩
      · exact Or.inr ⟨mem_product.mp hp, ht⟩
    · obtain ⟨hp, ht, _⟩ := mem_filter.mp hh
      exact Or.inr ⟨mem_product.mp hp, ht⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ × ℕ => w (q.1 + q.2))
    sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_union d, sum_union e, sum_diag] at h
  exact h

private theorem strict_split (f : ℕ → ℕ → ℕ) (sym : ∀ x y, f x y = f y x)
    {U V : Finset ℕ} (hd : Disjoint U V) :
    (∑ q ∈ ltPairs (U ∪ V), f q.1 q.2) =
      (∑ q ∈ ltPairs U, f q.1 q.2) + (∑ x ∈ U, ∑ y ∈ V, f x y) +
      ∑ q ∈ ltPairs V, f q.1 q.2 := by
  have unfoldPairs (A : Finset ℕ) :
      (∑ q ∈ ltPairs A, f q.1 q.2) =
        ∑ x ∈ A, ∑ y ∈ A, if x < y then f x y else 0 := by
    rw [ltPairs, sum_filter, sum_product]
  have cross :
      (∑ x ∈ U, ∑ y ∈ V, if x < y then f x y else 0) +
      (∑ y ∈ V, ∑ x ∈ U, if y < x then f y x else 0) =
      ∑ x ∈ U, ∑ y ∈ V, f x y := by
    rw [sum_comm (s := V) (t := U), ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    have hne : x ≠ y := fun h => disjoint_left.mp hd (h ▸ hx) hy
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt, sym y x]
  simp only [unfoldPairs, sum_union hd, sum_add_distrib]
  rw [← cross]
  ac_rfl

private theorem total_split (p m : ℕ) {U V : Finset ℕ} (hd : Disjoint U V) :
    totalPrice p m (U ∪ V) =
      totalPrice p m U + ((∑ x ∈ U, ∑ y ∈ V, pairPrice p m x y) + totalPrice p m V) := by
  have sym (x y : ℕ) : pairPrice p m x y = pairPrice p m y x := by
    rw [pairPrice, pairPrice, add_comm x y, Nat.dist_comm x y]
  unfold totalPrice
  rw [sum_union hd, strict_split _ sym hd]
  ac_rfl

private theorem pair_bound {c d : Cell} {x y : ℕ} (hx : InCell c x) (hy : InCell d y)
    (p m : ℕ) : pairPrice p m x y ≤ plus p m c d + gap p m c d :=
  Nat.add_le_add (plus_bound hx hy p m) (gap_bound hx hy p m)

private theorem row_bound {c : Cell} {x : ℕ} (hx : InCell c x)
    {S : List Cell} {A : Finset ℕ} (h : Fits S A) (p m : ℕ) :
    (∑ y ∈ A, pairPrice p m x y) ≤ row p m c S := by
  induction h with
  | nil => exact (sum_empty).le
  | @cons d s U V hc hu hd hs ih =>
    rw [sum_union hd]
    change _ ≤ d.n * (plus p m c d + gap p m c d) + row p m c s
    refine Nat.add_le_add ?_ ih
    calc
      _ ≤ ∑ _y ∈ U, (plus p m c d + gap p m c d) :=
        sum_le_sum fun y hy => pair_bound hx (hu y hy) p m
      _ = _ := by rw [sum_const, smul_eq_mul, hc]

private theorem within_bound {c : Cell} {U : Finset ℕ} (hc : U.card = c.n)
    (hu : ∀ x ∈ U, InCell c x) (hU : ∀ x ∈ U, x ≤ 546) (p m : ℕ) :
    totalPrice p m U ≤ within p m c := by
  have hlt := ltPairs_card U
  rw [hc] at hlt
  have hminus : c.n * (c.n - 1) / 2 = (ltPairs U).card := by
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have hplus : c.n * (c.n + 1) / 2 = c.n + (ltPairs U).card := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    totalPrice p m U ≤
        (∑ _x ∈ U, (sing p m c + plus p m c c)) +
        ∑ _q ∈ ltPairs U, (plus p m c c + gap p m c c) := by
      refine Nat.add_le_add (sum_le_sum fun x hx => ?_) (sum_le_sum fun q hq => ?_)
      · exact Nat.add_le_add (sing_bound (hu x hx) (hU x hx) p m)
          (plus_bound (hu x hx) (hu x hx) p m)
      · obtain ⟨h₁, h₂⟩ := mem_product.mp (mem_filter.mp hq).1
        exact pair_bound (hu _ h₁) (hu _ h₂) p m
    _ = within p m c := by
      rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, hc]
      change _ = c.n * sing p m c +
        (c.n * (c.n + 1) / 2 * plus p m c c + c.n * (c.n - 1) / 2 * gap p m c c)
      rw [hminus, hplus]
      ring

private theorem total_bound {A : Finset ℕ} {S : List Cell} (h : Fits S A)
    (hA : ∀ x ∈ A, x ≤ 546) (p m : ℕ) : totalPrice p m A ≤ capacity p m S := by
  induction h with
  | nil => simp [totalPrice, ltPairs, capacity]
  | @cons c s U V hc hu hd hs ih =>
    rw [total_split p m hd]
    change _ ≤ within p m c + (c.n * row p m c s + capacity p m s)
    have hU : ∀ x ∈ U, x ≤ 546 := fun x hx => hA x (mem_union.mpr (Or.inl hx))
    have hV : ∀ x ∈ V, x ≤ 546 := fun x hx => hA x (mem_union.mpr (Or.inr hx))
    refine Nat.add_le_add (within_bound hc hu hU p m) (Nat.add_le_add ?_ (ih hV))
    calc
      _ ≤ ∑ _x ∈ U, row p m c s :=
        sum_le_sum fun x hx => row_bound (hu x hx) hs p m
      _ = _ := by rw [sum_const, smul_eq_mul, hc]

/-- The capacity of any list of cells fitting the members below 546
dominates every contribution on the right side of the token cover. -/
theorem capacity_bound {A : Finset ℕ} {S : List Cell} (h : Fits S A)
    (hA : ∀ x ∈ A, x ≤ 546) (p m : ℕ) :
    (∑ x ∈ A, price p m x) + (∑ x ∈ A, price p m (546 - x)) +
    (∑ x ∈ A.filter (fun x => x % 2 = 0), price p m (x / 2)) +
    (∑ q ∈ ltPairs A, price p m (q.2 - q.1)) +
    (∑ q ∈ lowPairs A, price p m (q.1 + q.2)) +
    (∑ q ∈ highPairs A, price p m (q.1 + q.2)) ≤ capacity p m S := by
  refine le_trans ?_ (total_bound h hA p m)
  have dist : (∑ q ∈ ltPairs A, price p m (Nat.dist q.1 q.2)) =
      ∑ q ∈ ltPairs A, price p m (q.2 - q.1) := by
    exact sum_congr rfl fun q hq => by rw [Nat.dist_eq_sub_of_le (mem_filter.mp hq).2.le]
  simp only [totalPrice, onePrice, pairPrice, sum_add_distrib, dist, sum_filter]
  have := sums_le A (price p m)
  omega

#print axioms capacity_bound

end ClassicalSchur.Terminal710
