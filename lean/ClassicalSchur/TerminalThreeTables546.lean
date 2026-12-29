/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalTables546
import ClassicalSchur.TerminalThreeData546
import ClassicalSchur.TerminalThreeFree546

/-! # Kernel checks of the tables for three insertions -/

namespace ClassicalSchur.TerminalThree546
noncomputable section
open Finset TerminalData546 TerminalChecker546 TerminalInequality546 TerminalTables546
open TerminalThreeData546

/-- Weight of a leading low site and its half. -/
def lead (x : ℕ) : ℕ := wt x + if x % 2 = 0 then wt (x / 2) else 0

/-- The part of the price that has a positive sign. -/
private def plus (y : ℕ) : ℕ :=
  Nat.add (Nat.add 8000000 (Nat.mul 8 (Nat.add (wt y) (wt (Nat.sub 546 y)))))
    (Nat.add (cond (Nat.beq (Nat.mod y 2) 0) (Nat.mul 8 (wt (Nat.div y 2))) 0)
      (cond (Nat.ble y 272) (Nat.mul 4 (wt (Nat.mul 2 y))) 0))

private def tiltCheck (b y : ℕ) : Bool :=
  force (plus y) fun p =>
  force (Nat.add (lane (tiltOf b) 32 y)
    (cond (Nat.ble y 272) 0 (Nat.mul 4 (wt (Nat.mul 2 y))))) fun v =>
    and (Nat.ble p v) (allBelow 17 fun d =>
      force (Nat.add (Nat.succ (Nat.mul 17 b)) d) fun x =>
        or (Nat.ble (Nat.mul 2 x) y)
          (Nat.ble (Nat.add p (Nat.mul 16 (wt (Nat.add (Nat.sub x y) (Nat.sub y x))))) v))

private theorem tilts : allBelow 16 (fun b => allBelow 545 fun i =>
    tiltCheck b (Nat.succ i)) = true := by
  decide +kernel

theorem tilt_ge {b x y : ℕ} (hb : b < 16) (hx : 17 * b + 1 ≤ x) (hx' : x ≤ 17 * b + 17)
    (h : 1 ≤ y) (h' : y ≤ 545) :
    price wt 1000000 0 0 y + 8000000 +
      16 * ((if y < 2 * x then wt (Nat.dist x y) else 0 : ℕ) : ℤ) ≤
        ((lane (tiltOf b) 32 y : ℕ) : ℤ) := by
  have h := allBelow_spec (allBelow_spec tilts b hb) (y - 1) (by omega)
  rw [show Nat.succ (y - 1) = y by omega] at h
  simp only [tiltCheck, force_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h2 := allBelow_spec h2 (x - (17 * b + 1)) (by omega)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one, Bool.or_eq_true,
    Nat.ble_eq] at h1 h2
  rw [show 17 * b + 1 + (x - (17 * b + 1)) = x by omega] at h2
  rw [show x - y + (y - x) = Nat.dist x y from rfl] at h2
  have m2 : Nat.mod y 2 = y % 2 := rfl
  have d2 : Nat.div y 2 = y / 2 := rfl
  have b2 : Nat.ble y 272 = decide (y < 273) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
    omega
  simp only [plus, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h1 h2
  rw [m2, d2, b2] at h1 h2
  simp only [price]
  generalize wt (Nat.dist x y) = u at *
  generalize lane (tiltOf b) 32 y = v at *
  rcases Nat.mod_two_eq_zero_or_one y with e | e <;> by_cases l : y < 273 <;>
    by_cases k : y < 2 * x <;>
    simp only [e, l, k, decide_true, decide_false, Bool.cond_true, Bool.cond_false, ite_true,
      ite_false, show Nat.beq 0 0 = true from rfl, show Nat.beq 1 0 = false from rfl,
      one_ne_zero, Nat.cast_zero, Nat.cast_one] at h1 h2 ⊢ <;>
    omega

private def level : ℕ :=
  Nat.sub (Nat.add (Nat.mul 8 (target wt)) 184000000)
    (Nat.add (Nat.mul 4232 1000002) (Nat.add (Nat.mul 40 highMax) (Nat.mul 8 tailMax)))

private def goalCheck (v b d : ℕ) : Bool :=
  force (Nat.add (Nat.succ (Nat.mul 17 b)) d) fun x =>
    Nat.ble (Nat.add (lane goals 32 b) (Nat.mul 16 (Nat.add (wt x)
      (cond (Nat.beq (Nat.mod x 2) 0) (wt (Nat.div x 2)) 0)))) v

private theorem level_ble : Nat.ble 1 level = true := by decide +kernel

private theorem level_eq : level = 8 * target wt + 184000000 -
    (4232 * 1000002 + (40 * highMax + 8 * tailMax)) := by
  unfold level
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]

private theorem goalsOk :
    allBelow 16 (fun b => allBelow 17 fun d => goalCheck level b d) = true := by
  decide +kernel

attribute [local irreducible] level

private theorem level_pos : 1 ≤ level := by
  have h := level_ble
  rwa [Nat.ble_eq] at h

theorem goal_le {b x : ℕ} (hb : b < 16) (hx : 17 * b + 1 ≤ x) (hx' : x ≤ 17 * b + 17) :
    lane goals 32 b + 16 * lead x + 4232 * 1000002 + 40 * highMax + 8 * tailMax ≤
      8 * target wt + 184000000 := by
  have h2 := allBelow_spec (allBelow_spec goalsOk b hb) (x - (17 * b + 1)) (by omega)
  have h1 := level_pos
  simp only [goalCheck, force_eq, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.ble_eq] at h2
  rw [show 17 * b + 1 + (x - (17 * b + 1)) = x by omega] at h2
  have e : (cond (Nat.beq (Nat.mod x 2) 0) (wt (Nat.div x 2)) 0) =
      if x % 2 = 0 then wt (x / 2) else 0 := by
    change (cond (Nat.beq (x % 2) 0) (wt (x / 2)) 0) = _
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e] <;> rfl
  rw [e] at h2
  rw [level_eq] at h1 h2
  unfold lead
  omega

private theorem highs : allBelow 272 (fun i => Nat.ble (wt (Nat.add 274 i)) highMax) = true := by
  decide +kernel

private theorem tails : allBelow 136 (fun i => Nat.ble (wt (Nat.succ i)) tailMax) = true := by
  decide +kernel

theorem high_le {z : ℕ} (h : 274 ≤ z) (h' : z ≤ 545) : wt z ≤ highMax := by
  have := Nat.le_of_ble_eq_true (allBelow_spec highs (z - 274) (by omega))
  rwa [show Nat.add 274 (z - 274) = z by simp only [Nat.add_eq]; omega] at this

theorem tail_le (z : ℕ) (h : 1 ≤ z) (h' : z ≤ 136) : wt z ≤ tailMax := by
  have := Nat.le_of_ble_eq_true (allBelow_spec tails (z - 1) (by omega))
  rwa [show Nat.succ (z - 1) = z by omega] at this

/-- Top-`m` sums by a threshold: the `m`-th increment serves as threshold. -/
private def priceCheck (P T i m : ℕ) : Bool :=
  force (lane P 32 (Nat.add (Nat.mul 32 i) m)) fun v =>
  force (Nat.sub v (lane P 32 (Nat.add (Nat.mul 32 i) (Nat.sub m 1)))) fun u =>
  force (lo i) fun a =>
    Nat.ble (Nat.add (Nat.mul m u) (Nat.rec (motive := fun _ => ℕ) 0
      (fun d s => Nat.add (Nat.sub (lane T 32 (Nat.add a d)) u) s)
      (Nat.sub (Nat.succ (hi i)) a))) v

private theorem recSum (f : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun d s => Nat.add (f d) s) n = ∑ d ∈ range n, f d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; exact Nat.add_comm _ _

private theorem price_spec {P T i : ℕ} {S : Finset ℕ}
    (h : priceCheck P T i S.card = true) (hS : ∀ x ∈ S, lo i ≤ x ∧ x ≤ hi i) :
    ∑ x ∈ S, lane T 32 x ≤ lane P 32 (32 * i + S.card) := by
  simp only [priceCheck, force_eq] at h
  rw [recSum (fun d => Nat.sub (lane T 32 (Nat.add (lo i) d)) _)] at h
  have h := Nat.le_of_ble_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one] at h
  refine le_trans ?_ h
  generalize lane P 32 (32 * i + S.card) - lane P 32 (32 * i + (S.card - 1)) = u
  calc ∑ x ∈ S, lane T 32 x ≤ ∑ x ∈ S, (u + (lane T 32 x - u)) :=
        sum_le_sum fun x _ => by omega
    _ = S.card * u + ∑ x ∈ S, (lane T 32 x - u) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
    _ ≤ _ := by
        refine Nat.add_le_add_left ?_ _
        rw [← sum_image (s := range (hi i + 1 - lo i)) (g := fun d => lo i + d)
          (f := fun x => lane T 32 x - u) (by intro a _ b _ h; simpa using h)]
        refine sum_le_sum_of_subset fun x hx => ?_
        have := hS x hx
        exact mem_image.mpr ⟨x - lo i, mem_range.mpr (by omega), by omega⟩

private def priceBlock (b : ℕ) : Bool :=
  allBelow 62 fun i => allBelow 24 fun m =>
    priceCheck (priceOf b) (tiltOf b) (Nat.add i 2) (Nat.succ m)

private theorem prices0 : allBelow 4 (fun b => priceBlock b) = true := by decide +kernel
private theorem prices1 : allBelow 4 (fun b => priceBlock (Nat.add b 4)) = true := by
  decide +kernel
private theorem prices2 : allBelow 4 (fun b => priceBlock (Nat.add b 8)) = true := by
  decide +kernel
private theorem prices3 : allBelow 4 (fun b => priceBlock (Nat.add b 12)) = true := by
  decide +kernel

private theorem blockOk {b : ℕ} (hb : b < 16) : priceBlock b = true := by
  have e (k : ℕ) (h : k ≤ b) : Nat.add (b - k) k = b := by simp only [Nat.add_eq]; omega
  by_cases h1 : b < 4
  · exact allBelow_spec prices0 b h1
  by_cases h2 : b < 8
  · have := allBelow_spec prices1 (b - 4) (by omega)
    rwa [e 4 (by omega)] at this
  by_cases h3 : b < 12
  · have := allBelow_spec prices2 (b - 8) (by omega)
    rwa [e 8 (by omega)] at this
  · have := allBelow_spec prices3 (b - 12) (by omega)
    rwa [e 12 (by omega)] at this

theorem price_le {b i : ℕ} {S : Finset ℕ} (hb : b < 16) (h : 2 ≤ i) (h' : i < 64)
    (hc : S.card ≤ 24) (hS : ∀ x ∈ S, lo i ≤ x ∧ x ≤ hi i) :
    ∑ x ∈ S, lane (tiltOf b) 32 x ≤ lane (priceOf b) 32 (32 * i + S.card) := by
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [card_eq_zero.mp h0]
    simp
  have := allBelow_spec (allBelow_spec (blockOk hb) (i - 2) (by omega)) (S.card - 1) (by omega)
  rw [show Nat.add (i - 2) 2 = i by simp only [Nat.add_eq]; omega,
    show Nat.succ (S.card - 1) = S.card by omega] at this
  exact price_spec this hS

end

end ClassicalSchur.TerminalThree546
