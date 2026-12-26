/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Validity of the upper26 affine minorants

Each selector profile gives a lower bound, whether or not the profile itself
comes from a terminal class.
-/
namespace ClassicalSchur.Upper26Cuts

open Finset

/-- The loss beneath the cap 303 for an integer argument. -/
def hinge (z : ℤ) : ℤ := max 0 z

/-- Select either an affine expression or the zero minorant. -/
def selected (take : Bool) (z : ℤ) : ℤ := if take then z else 0

private theorem selected_le (take : Bool) (z : ℤ) : selected take z ≤ hinge z := by
  cases take with
  | false => exact le_max_left _ _
  | true => exact le_max_right _ _

/-- Pair losses for increasing low and reflected lists.  The gap terms are
represented as positive-part expressions so this definition is valid even
without the interval and ordering hypotheses. -/
def pairLoss {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ) : ℤ :=
  (∑ i, ∑ j, if i < j then hinge (303 + low i - low j) else 0) +
  (∑ i, ∑ j, if i < j then hinge (303 + high i - high j) else 0) +
  (∑ i, ∑ j, if i ≤ j then hinge (303 - low i - low j) else 0) +
  (∑ i, ∑ j, (hinge (high j + low i - 243) + hinge (high j - low i - 243)))

/-- A cut takes all affine gap minorants and independently selects the
low-sum and each of the two mixed affine minorants. -/
def cut {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ)
    (lowSum : Fin p → Fin p → Bool)
    (mixedPlus mixedMinus : Fin p → Fin q → Bool) : ℤ :=
  (∑ i, ∑ j, if i < j then 303 + low i - low j else 0) +
  (∑ i, ∑ j, if i < j then 303 + high i - high j else 0) +
  (∑ i, ∑ j, if i ≤ j then selected (lowSum i j) (303 - low i - low j) else 0) +
  (∑ i, ∑ j, (selected (mixedPlus i j) (high j + low i - 243) +
    selected (mixedMinus i j) (high j - low i - 243)))

/-- Every choice of affine minorants gives a lower bound for pair losses.
No hypothesis on the selector or the lists is needed. -/
theorem cut_le_pairLoss {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ)
    (lowSum : Fin p → Fin p → Bool)
    (mixedPlus mixedMinus : Fin p → Fin q → Bool) :
    cut low high lowSum mixedPlus mixedMinus ≤ pairLoss low high := by
  unfold cut pairLoss
  apply add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split <;> simp [hinge]
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split <;> simp [hinge]
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact selected_le _ _
    · exact le_rfl
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact add_le_add (selected_le _ _) (selected_le _ _)

/-- Summing any finite family of cuts preserves the lower bound. -/
theorem sum_cuts_le {p q r : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ)
    (lowSum : Fin r → Fin p → Fin p → Bool)
    (mixedPlus mixedMinus : Fin r → Fin p → Fin q → Bool) :
    (∑ t : Fin r, cut low high (lowSum t) (mixedPlus t) (mixedMinus t)) ≤
      (r : ℤ) * pairLoss low high := by
  calc
    _ ≤ ∑ _t : Fin r, pairLoss low high :=
      sum_le_sum fun t _ => cut_le_pairLoss low high (lowSum t) (mixedPlus t) (mixedMinus t)
    _ = _ := by simp



/-- Constant and low/high coefficients, indexed separately. -/
abbrev Coeff (p q : ℕ) := Option (Fin p ⊕ Fin q) → ℤ

def values {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ) :
    Option (Fin p ⊕ Fin q) → ℤ :=
  fun x => x.elim 1 (Sum.elim low high)

def evalCoeff {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ) : Coeff p q →+ ℤ where
  toFun c := ∑ k, c k * values low high k
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply, add_mul, sum_add_distrib]

def atom {p q : ℕ} (k : Option (Fin p ⊕ Fin q)) (v : ℤ) : Coeff p q :=
  Pi.single k v

theorem eval_atom {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ)
    (k : Option (Fin p ⊕ Fin q)) (v : ℤ) :
    evalCoeff low high (atom k v) = v * values low high k := by
  classical
  change (∑ x, (Pi.single k v : Coeff p q) x * values low high x) = _
  rw [Finset.sum_eq_single k]
  · simp
  · intro x _ h
    simp [h]
  · simp

def constant {p q : ℕ} (v : ℤ) : Coeff p q := atom none v

def lowVar {p q : ℕ} (i : Fin p) : Coeff p q := atom (some (.inl i)) 1

def highVar {p q : ℕ} (j : Fin q) : Coeff p q := atom (some (.inr j)) 1

@[simp] theorem eval_constant {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ) (v : ℤ) :
    evalCoeff low high (constant v) = v := by
  simp [constant, eval_atom, values]

@[simp] theorem eval_lowVar {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ) (i : Fin p) :
    evalCoeff low high (lowVar i) = low i := by
  simp [lowVar, eval_atom, values]

@[simp] theorem eval_highVar {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ) (i : Fin q) :
    evalCoeff low high (highVar i) = high i := by
  simp [highVar, eval_atom, values]

/-- Coefficients of one cut, specified without any mutation or indexing
outside the finite lists. -/
def cutCoeff {p q : ℕ} (lowSum : Fin p → Fin p → Bool)
    (mixedPlus mixedMinus : Fin p → Fin q → Bool) : Coeff p q :=
  (∑ i, ∑ j, if i < j then constant 303 + lowVar i - lowVar j else 0) +
  (∑ i, ∑ j, if i < j then constant 303 + highVar i - highVar j else 0) +
  (∑ i, ∑ j, if i ≤ j then
    (if lowSum i j then constant 303 - lowVar i - lowVar j else 0) else 0) +
  (∑ i, ∑ j,
    ((if mixedPlus i j then highVar j + lowVar i - constant 243 else 0) +
     (if mixedMinus i j then highVar j - lowVar i - constant 243 else 0)))

theorem eval_cutCoeff {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ)
    (lowSum : Fin p → Fin p → Bool) (plus minus : Fin p → Fin q → Bool) :
    evalCoeff low high (cutCoeff lowSum plus minus) = cut low high lowSum plus minus := by
  have eval_ite (P : Prop) [Decidable P] (a b : Coeff p q) :
      evalCoeff low high (if P then a else b) =
        if P then evalCoeff low high a else evalCoeff low high b := by split <;> rfl
  simp only [cutCoeff, cut, map_add, map_sub, map_sum, eval_ite, map_zero,
    eval_constant, eval_lowVar, eval_highVar, selected]


/-- Sum of coefficient vectors for a finite family of independently
selected cuts. -/
def sumCutCoeff {p q r : ℕ}
    (lowSum : Fin r → Fin p → Fin p → Bool)
    (plus minus : Fin r → Fin p → Fin q → Bool) : Coeff p q :=
  ∑ t, cutCoeff (lowSum t) (plus t) (minus t)

theorem eval_sumCutCoeff {p q r : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ)
    (lowSum : Fin r → Fin p → Fin p → Bool)
    (plus minus : Fin r → Fin p → Fin q → Bool) :
    evalCoeff low high (sumCutCoeff lowSum plus minus) =
      ∑ t, cut low high (lowSum t) (plus t) (minus t) := by
  simp [sumCutCoeff, map_sum, eval_cutCoeff]

/-- The coefficient vector evaluates as the usual constant and two dot
products consumed by the dynamic program. -/
theorem evalCoeff_expanded {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ)
    (c : Coeff p q) :
    evalCoeff low high c = c none +
      (∑ i, c (some (.inl i)) * low i) +
      ∑ j, c (some (.inr j)) * high j := by
  simp [evalCoeff, values, add_assoc]


/-- The profile only selects cuts. It need not describe a feasible pair of
site lists. -/
def profileLow {p : ℕ} (profile : Fin p → ℤ) (i j : Fin p) : Bool :=
  decide (profile i + profile j < 303)

def profilePlus {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ)
    (i : Fin p) (j : Fin q) : Bool := decide (high j + low i > 243)

def profileMinus {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ)
    (i : Fin p) (j : Fin q) : Bool := decide (high j - low i > 243)

/-- Sum the coefficients selected by a finite family of profiles. -/
def profileCoeffs {p q r : ℕ} (low : Fin r → Fin p → ℤ)
    (high : Fin r → Fin q → ℤ) : Coeff p q :=
  sumCutCoeff (fun t => profileLow (low t))
    (fun t => profilePlus (low t) (high t))
    (fun t => profileMinus (low t) (high t))

/-- Any list of profiles produces a valid affine lower bound. -/
theorem profileCoeffs_bound {p q r : ℕ}
    (low : Fin p → ℤ) (high : Fin q → ℤ)
    (plow : Fin r → Fin p → ℤ) (phigh : Fin r → Fin q → ℤ) :
    evalCoeff low high (profileCoeffs plow phigh) ≤ (r : ℤ) * pairLoss low high := by
  unfold profileCoeffs
  rw [eval_sumCutCoeff]
  exact sum_cuts_le low high _ _ _


/-- Coefficient vector selected by one profile. -/
def profileCut {p q : ℕ} (low : Fin p → ℤ) (high : Fin q → ℤ) : Coeff p q :=
  cutCoeff (profileLow low) (profilePlus low high) (profileMinus low high)

/-- List form for independently checked, fixed-profile certificates. -/
def profileListCoeffs {p q : ℕ} (profiles : List ((Fin p → ℤ) × (Fin q → ℤ))) : Coeff p q :=
  (profiles.map fun profile => profileCut profile.1 profile.2).sum

theorem profileListCoeffs_bound {p q : ℕ}
    (low : Fin p → ℤ) (high : Fin q → ℤ)
    (profiles : List ((Fin p → ℤ) × (Fin q → ℤ))) :
    evalCoeff low high (profileListCoeffs profiles) ≤ (profiles.length : ℤ) * pairLoss low high := by
  induction profiles with
  | nil => simp [profileListCoeffs]
  | cons profile rest ih =>
    have step := cut_le_pairLoss low high (profileLow profile.1)
      (profilePlus profile.1 profile.2) (profileMinus profile.1 profile.2)
    have eval := eval_cutCoeff low high (profileLow profile.1)
      (profilePlus profile.1 profile.2) (profileMinus profile.1 profile.2)
    simp only [profileListCoeffs, List.map_cons, List.sum_cons, map_add, List.length_cons,
      Nat.cast_succ, add_mul, one_mul] at ih ⊢
    change evalCoeff low high (cutCoeff (profileLow profile.1)
      (profilePlus profile.1 profile.2) (profileMinus profile.1 profile.2)) + _ ≤ _
    rw [eval]
    omega

end ClassicalSchur.Upper26Cuts
