/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalInequality546
import ClassicalSchur.TerminalChecker546

/-!
# Kernel checks of the size-25 certificate tables

Each table entry bounds every site, pair sum or block sum in its cells.
-/

namespace ClassicalSchur.TerminalTables546
noncomputable section
open Finset TerminalData546 TerminalChecker546 TerminalInequality546

def allBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => and (p i) ih) n

theorem allBelow_spec {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) :
    ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h' : (p n && allBelow n p) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with k | k
    · exact ih h'.2 i k
    · exact k ▸ h'.1

/-- The weight. -/
def wt (z : ℕ) : ℕ := lane weightTable 24 z

private def pairRow (x : ℕ) : Bool :=
  allBelow (Nat.sub 546 x) fun d =>
    Nat.ble (Nat.add (Nat.mul 1000000 (Nat.add (wt (Nat.add (Nat.mul 2 x) d)) (wt d)))
        (Nat.mul 2 (Nat.mul (wt x) (wt (Nat.add x d)))))
      (Nat.add 4000000 (Nat.mul 2000000 (Nat.add (wt x) (wt (Nat.add x d)))))

private theorem pair0 : allBelow 180 (fun i => pairRow (Nat.succ i)) = true := by
  decide +kernel
private theorem pair1 : allBelow 366 (fun i => pairRow (Nat.add i 180)) = true := by
  decide +kernel

theorem pairBound : PairBound wt 1000000 2 := by
  intro x y hx hxy hy
  have hrow : pairRow x = true := by
    by_cases h : x < 180
    · have := allBelow_spec pair0 (x - 1) (by omega)
      rwa [show Nat.succ (x - 1) = x by omega] at this
    · have := allBelow_spec pair1 (x - 180) (by omega)
      rwa [show Nat.add (x - 180) 180 = x by simp only [Nat.add_eq]; omega] at this
  have h := Nat.le_of_ble_eq_true
    (allBelow_spec hrow (y - x) (by simp only [Nat.sub_eq]; omega))
  simp only [Nat.add_eq, Nat.mul_eq] at h
  rw [show 2 * x + (y - x) = x + y by omega, show x + (y - x) = y by omega] at h
  zify at h
  linarith

private def cellCheck (i : ℕ) : Bool :=
  (Nat.ble 1 (lo i)) && (Nat.ble (lo i) (hi i)) && (Nat.ble (hi i) 545) &&
    (Nat.ble (hi i) 272 || Nat.ble 274 (lo i))

private theorem cells : allBelow 62 (fun i => cellCheck (Nat.add i 2)) = true := by
  decide +kernel

theorem cell_ok {i : ℕ} (h : 2 ≤ i) (h' : i < 64) :
    1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 545 ∧ (hi i ≤ 272 ∨ 274 ≤ lo i) := by
  have := allBelow_spec cells (i - 2) (by omega)
  rw [show Nat.add (i - 2) 2 = i by simp only [Nat.add_eq]; omega] at this
  simpa [cellCheck, and_assoc] using this

private def splitCheck (i : ℕ) : Bool :=
  Nat.beq (lo (2 * i)) (lo i) && Nat.beq (lo (2 * i + 1)) (hi (2 * i) + 1) &&
    Nat.beq (hi (2 * i + 1)) (hi i) && Nat.beq (lo i + half i) (hi (2 * i) + 1) &&
    Nat.beq (hi (2 * i) + half i) (hi i)

private theorem splits : allBelow 30 (fun i => splitCheck (Nat.add i 2)) = true := by
  decide +kernel

theorem split_ok {i : ℕ} (h : 2 ≤ i) (h' : i ≤ 31) :
    lo (2 * i) = lo i ∧ lo (2 * i + 1) = hi (2 * i) + 1 ∧ hi (2 * i + 1) = hi i ∧
      lo i + half i = hi (2 * i) + 1 ∧ hi (2 * i) + half i = hi i := by
  have := allBelow_spec splits (i - 2) (by omega)
  rw [show Nat.add (i - 2) 2 = i by simp only [Nat.add_eq]; omega] at this
  simpa [splitCheck, and_assoc] using this

theorem root_ok : lo 2 = 1 ∧ hi 2 = 272 ∧ lo 3 = 274 ∧ hi 3 = 545 := by
  decide +kernel

/-- `v` is zero or at most eight times the weight on `[a,b]`. -/
private def least (v a b : ℕ) : Bool :=
  allBelow (Nat.sub (Nat.succ b) a) fun d => Nat.ble v (Nat.mul 8 (wt (Nat.add a d)))

private theorem least_spec {v a b : ℕ} (h : least v a b = true) :
    ∀ z, a ≤ z → z ≤ b → v ≤ 8 * wt z := by
  intro z h1 h2
  have := Nat.le_of_ble_eq_true
    (allBelow_spec h (z - a) (by simp only [Nat.sub_eq, Nat.succ_eq_add_one]; omega))
  simp only [Nat.add_eq, Nat.mul_eq] at this
  rwa [show a + (z - a) = z by omega] at this

private def spillCheck (i k : ℕ) : Bool :=
  force (lane spillTable 24 (Nat.add (Nat.mul 64 i) k)) fun v =>
    Nat.beq v 0 || (force (Nat.add (lo i) (lo k)) fun a =>
      Nat.ble 547 a && least v a (Nat.add (hi i) (hi k)))

@[simp] theorem force_eq {β : Type} (n : ℕ) (k : ℕ → β) : force n k = k n := by
  cases n <;> rfl

private theorem spills : allBelow 62 (fun i => allBelow 62 fun k =>
    spillCheck (Nat.add i 2) (Nat.add k 2)) = true := by
  decide +kernel

theorem spill_ok {i k x y : ℕ} (hi2 : 2 ≤ i) (hi64 : i < 64) (hk2 : 2 ≤ k) (hk64 : k < 64)
    (hx : lo i ≤ x ∧ x ≤ hi i) (hy : lo k ≤ y ∧ y ≤ hi k) :
    lane spillTable 24 (64 * i + k) ≤ if 546 < x + y then 8 * wt (x + y) else 0 := by
  have h := allBelow_spec (allBelow_spec spills (i - 2) (by omega)) (k - 2) (by omega)
  rw [show Nat.add (i - 2) 2 = i by simp only [Nat.add_eq]; omega,
    show Nat.add (k - 2) 2 = k by simp only [Nat.add_eq]; omega] at h
  simp only [spillCheck, force_eq, Nat.add_eq, Nat.mul_eq, Bool.or_eq_true,
    Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with h | ⟨h, h'⟩
  · rw [h]; exact Nat.zero_le _
  · have := Nat.le_of_ble_eq_true h
    rw [ite_eq_left (by omega)]
    exact least_spec h' _ (by omega) (by omega)

private def blockCheck (a b : ℕ) : Bool :=
  force (lane blockTable 24 (Nat.add (Nat.mul 16 a) b)) fun v =>
    Nat.beq v 0 || least v (Nat.mul 2 (Nat.succ (Nat.mul 17 a))) (Nat.mul 34 (Nat.succ b))

private theorem blocks :
    allBelow 16 (fun a => allBelow 16 fun b => blockCheck a b) = true := by
  decide +kernel

theorem block_ok {i j z : ℕ} (h1 : 1 ≤ lo i) (h2 : lo i ≤ 272) (h3 : 1 ≤ hi j)
    (h4 : hi j ≤ 272) (hz : 2 * lo i ≤ z) (hz' : z ≤ 2 * hi j) :
    blockWeight i j ≤ 8 * wt z := by
  have h := allBelow_spec (allBelow_spec blocks ((lo i - 1) / 17) (by omega))
    ((hi j - 1) / 17) (by omega)
  simp only [blockCheck, force_eq, Nat.add_eq, Nat.mul_eq, Bool.or_eq_true, Nat.beq_eq,
    Nat.succ_eq_add_one] at h
  change lane blockTable 24 (16 * ((lo i - 1) / 17) + (hi j - 1) / 17) ≤ _
  rcases h with h | h
  · rw [h]; exact Nat.zero_le _
  · exact least_spec h _ (by omega) (by omega)

/-- Terms common to both shifted prices. -/
private def tiltCheck (x : ℕ) : Bool :=
  force (Nat.add (Nat.mul 8 (wt (Nat.sub 546 x)))
    (Nat.add (cond (Nat.beq (Nat.mod x 2) 0) (Nat.mul 8 (wt (Nat.div x 2))) 2000000)
      (cond (Nat.ble x 272) (Nat.mul 4 (wt (Nat.mul 2 x))) 0))) fun s =>
  force (cond (Nat.ble x 272) 0 (Nat.mul 4 (wt (Nat.mul 2 x)))) fun d =>
    Nat.beq (Nat.add (lane tiltTable0 32 x) d) (Nat.add 24000000 s) &&
    Nat.beq (Nat.add (lane tiltTable1 32 x) d)
      (Nat.add (Nat.add 16000000 (Nat.mul 8 (wt x))) s)

private theorem tilts : allBelow 545 (fun i => tiltCheck (Nat.succ i)) = true := by
  decide +kernel

theorem tilt_ok {x : ℕ} (h : 1 ≤ x) (h' : x ≤ 545) :
    ((lane tiltTable0 32 x : ℕ) : ℤ) = price wt 1000000 (-1) 2 x + 16000000 ∧
      ((lane tiltTable1 32 x : ℕ) : ℤ) = price wt 1000000 0 2 x + 16000000 := by
  have h := allBelow_spec tilts (x - 1) (by omega)
  rw [show Nat.succ (x - 1) = x by omega] at h
  simp only [tiltCheck, force_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Bool.and_eq_true,
    Nat.beq_eq] at h
  have m2 : Nat.mod x 2 = x % 2 := rfl
  have d2 : Nat.div x 2 = x / 2 := rfl
  have b2 : Nat.ble x 272 = decide (x < 273) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
    omega
  rw [m2, d2, b2] at h
  simp only [price]
  rcases Nat.mod_two_eq_zero_or_one x with e | e <;> by_cases l : x < 273 <;>
    simp only [e, l, decide_true, decide_false, Bool.cond_true, Bool.cond_false, ite_true, ite_false,
      show Nat.beq 0 0 = true from rfl, show Nat.beq 1 0 = false from rfl,
      one_ne_zero, Nat.cast_zero, Nat.cast_one] at h ⊢ <;>
    omega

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

private theorem prices0 : allBelow 62 (fun i => allBelow 24 fun m =>
    priceCheck priceTable0 tiltTable0 (Nat.add i 2) (Nat.succ m)) = true := by
  decide +kernel
private theorem prices1 : allBelow 62 (fun i => allBelow 24 fun m =>
    priceCheck priceTable1 tiltTable1 (Nat.add i 2) (Nat.succ m)) = true := by
  decide +kernel

theorem price_ok {i : ℕ} {S : Finset ℕ} (h : 2 ≤ i) (h' : i < 64) (hc : S.card ≤ 24)
    (hS : ∀ x ∈ S, lo i ≤ x ∧ x ≤ hi i) :
    ∑ x ∈ S, lane tiltTable0 32 x ≤ lane priceTable0 32 (32 * i + S.card) ∧
      ∑ x ∈ S, lane tiltTable1 32 x ≤ lane priceTable1 32 (32 * i + S.card) := by
  have e : Nat.add (i - 2) 2 = i := by simp only [Nat.add_eq]; omega
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [card_eq_zero.mp h0]
    simp
  have e' : Nat.succ (S.card - 1) = S.card := by omega
  constructor
  · have := allBelow_spec (allBelow_spec prices0 (i - 2) (by omega)) (S.card - 1) (by omega)
    rw [e, e'] at this
    exact price_spec this hS
  · have := allBelow_spec (allBelow_spec prices1 (i - 2) (by omega)) (S.card - 1) (by omega)
    rw [e, e'] at this
    exact price_spec this hS

theorem goal_ok : goal0 + 4608 * 1000002 + 2000000 = 8 * target wt + 400000000 ∧
    goal1 + 4608 * 1000002 = 8 * target wt + 400000000 := by
  decide +kernel

end

end ClassicalSchur.TerminalTables546
