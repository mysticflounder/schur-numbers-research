/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib
import ClassicalSchur.Upper26Finite.Core

/-!
# Soundness of the size-26 two-list dynamic program

This module proves the array program bounds every sequence of skips and placements
whose intermediate costs satisfy the sentinel condition. The set bridge supplies
such a sequence for maximal classes of size 26.
-/

namespace ClassicalSchur.Upper26DPSound

/-- Flattened coordinates are in bounds and decode to their original values. -/
private theorem index_facts {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) :
    i*(q+1)+j < (p+1)*(q+1) ∧
    (i*(q+1)+j)/(q+1) = i ∧ (i*(q+1)+j)%(q+1) = j := by
  have hq : j < q+1 := by omega
  constructor
  · nlinarith
  constructor
  · rw [Nat.mul_comm i (q+1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq, Nat.add_zero]
  · rw [Nat.mul_comm i (q+1), Nat.mul_add_mod, Nat.mod_eq_of_lt hq]

/-- The skip option is always present in each array update. -/
theorem step_le_skip {p q y h x i j : ℕ} (low high previous : Array ℤ)
    (hi : i ≤ p) (hj : j ≤ q) :
    (Upper26Finite.step p q y h x low high previous)[i*(q+1)+j]! ≤ previous[i*(q+1)+j]! := by
  obtain ⟨hb, hd, hm⟩ := index_facts hi hj
  have helem : i*(q+1)+j < (Upper26Finite.step p q y h x low high previous).size := by
    simpa [Upper26Finite.step] using hb
  have eqget : (Upper26Finite.step p q y h x low high previous)[i*(q+1)+j]! =
      (Upper26Finite.step p q y h x low high previous)[i*(q+1)+j] :=
    by simp [helem]
  rw [eqget]
  simp only [Upper26Finite.step, Array.getElem_ofFn, hd, hm]
  split <;> split <;> (try split) <;> (try split) <;> simp_all [Id.run, pure, Pure.pure]

/-- A reachable low predecessor supplies an option in the array update. -/
theorem step_le_low {p q y h x i j : ℕ} (low high previous : Array ℤ)
    (hi : i ≤ p) (hj : j ≤ q) (ipos : 0 < i)
    (reachable : previous[(i-1)*(q+1)+j]! ≠ Upper26Finite.infinity) :
    (Upper26Finite.step p q y h x low high previous)[i*(q+1)+j]! ≤
      previous[(i-1)*(q+1)+j]! + (x:ℤ)*low[i-1]! +
        (h:ℤ)*(Upper26Finite.single x y + (j*303:ℕ)) := by
  obtain ⟨hb, hd, hm⟩ := index_facts hi hj
  have helem : i*(q+1)+j < (Upper26Finite.step p q y h x low high previous).size := by
    simpa [Upper26Finite.step] using hb
  have eqget : (Upper26Finite.step p q y h x low high previous)[i*(q+1)+j]! =
      (Upper26Finite.step p q y h x low high previous)[i*(q+1)+j] := by simp [helem]
  rw [eqget]
  simp only [Upper26Finite.step, Array.getElem_ofFn, hd, hm]
  simp only [ipos, ite_true, bne_iff_ne, Id.run, pure, Pure.pure]
  split <;> split <;> (try split) <;> simp_all

/-- A reachable high predecessor supplies an option in the array update. -/
theorem step_le_high {p q y h x i j : ℕ} (low high previous : Array ℤ)
    (hi : i ≤ p) (hj : j ≤ q) (jpos : 0 < j)
    (reachable : previous[i*(q+1)+(j-1)]! ≠ Upper26Finite.infinity) :
    (Upper26Finite.step p q y h x low high previous)[i*(q+1)+j]! ≤
      previous[i*(q+1)+(j-1)]! + (x:ℤ)*high[j-1]! +
        (h:ℤ)*Upper26Finite.single (546-x) y := by
  obtain ⟨hb, hd, hm⟩ := index_facts hi hj
  have helem : i*(q+1)+j < (Upper26Finite.step p q y h x low high previous).size := by
    simpa [Upper26Finite.step] using hb
  have eqget : (Upper26Finite.step p q y h x low high previous)[i*(q+1)+j]! =
      (Upper26Finite.step p q y h x low high previous)[i*(q+1)+j] := by simp [helem]
  rw [eqget]
  simp only [Upper26Finite.step, Array.getElem_ofFn, hd, hm]
  simp only [jpos, ite_true, bne_iff_ne, Id.run, pure, Pure.pure]
  split <;> (try split) <;> simp_all

/-- Costs used when inserting the next low or reflected-high site. -/
def lowPrice (y h : ℕ) (low : Array ℤ) (x i j : ℕ) : ℤ :=
  (x : ℤ)*low[i-1]! + (h : ℤ)*(Upper26Finite.single x y + (j*303 : ℕ))

def highPrice (y h : ℕ) (high : Array ℤ) (x _i j : ℕ) : ℤ :=
  (x : ℤ)*high[j-1]! + (h : ℤ)*Upper26Finite.single (546-x) y

/-- A placement path whose previous costs never reach the array sentinel. -/
inductive BoundedPath (lowCost highCost : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ → Prop
  | start : BoundedPath lowCost highCost 0 0 0 0
  | skip {x i j c} : BoundedPath lowCost highCost x i j c →
      BoundedPath lowCost highCost (x+1) i j c
  | low {x i j c} : BoundedPath lowCost highCost x i j c → c < Upper26Finite.infinity →
      BoundedPath lowCost highCost (x+1) (i+1) j (c + lowCost (x+1) (i+1) j)
  | high {x i j c} : BoundedPath lowCost highCost x i j c → c < Upper26Finite.infinity →
      BoundedPath lowCost highCost (x+1) i (j+1) (c + highCost (x+1) i (j+1))

/-- A sequence of skips and low or high placements. -/
inductive Path (lowCost highCost : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ → Prop
  | start : Path lowCost highCost 0 0 0 0
  | skip {x i j c} : Path lowCost highCost x i j c →
      Path lowCost highCost (x+1) i j c
  | low {x i j c} : Path lowCost highCost x i j c →
      Path lowCost highCost (x+1) (i+1) j (c + lowCost (x+1) (i+1) j)
  | high {x i j c} : Path lowCost highCost x i j c →
      Path lowCost highCost (x+1) i (j+1) (c + highCost (x+1) i (j+1))

/-- A uniform upper bound for each placement bounds all intermediate costs,
so no predecessor can equal the sentinel. -/
theorem path_bounded {lowCost highCost : ℕ → ℕ → ℕ → ℤ}
    {n p q x i j : ℕ} {K c : ℤ}
    (hK : 0 ≤ K)
    (hsentinel : (n : ℤ)*K < Upper26Finite.infinity)
    (hcost : ∀ x i j, x ≤ n → i ≤ p → j ≤ q →
       lowCost x i j ≤ K ∧ highCost x i j ≤ K)
    (path : Path lowCost highCost x i j c) (hx : x ≤ n) (hi : i ≤ p) (hj : j ≤ q) :
    BoundedPath lowCost highCost x i j c ∧ c ≤ (x : ℤ)*K := by
  induction path with
  | start => exact ⟨.start, by simp⟩
  | @skip x i j c path ih =>
    obtain ⟨hp, hc⟩ := ih (by omega) hi hj
    constructor
    · exact .skip hp
    · push_cast; nlinarith
  | @low x i j c path ih =>
    obtain ⟨hp, hc⟩ := ih (by omega) (by omega) hj
    have hx' : (x : ℤ) ≤ n := by exact_mod_cast (show x ≤ n by omega)
    have hbound : c < Upper26Finite.infinity := by nlinarith
    have hstep := (hcost (x+1) (i+1) j hx hi hj).1
    constructor
    · exact .low hp hbound
    · push_cast; nlinarith
  | @high x i j c path ih =>
    obtain ⟨hp, hc⟩ := ih (by omega) hi (by omega)
    have hx' : (x : ℤ) ≤ n := by exact_mod_cast (show x ≤ n by omega)
    have hbound : c < Upper26Finite.infinity := by nlinarith
    have hstep := (hcost (x+1) i (j+1) hx hi hj).2
    constructor
    · exact .high hp hbound
    · push_cast; nlinarith

/-- The executable array dynamic program bounds every sentinel-bounded path. -/
theorem run_le_path {p q y h x i j : ℕ} {low high : Array ℤ} {c : ℤ}
    (path : BoundedPath (lowPrice y h low) (highPrice y h high) x i j c)
    (hi : i ≤ p) (hj : j ≤ q) :
    (Upper26Finite.run p q y h low high x)[i*(q+1)+j]! ≤ c := by
  induction path with
  | start => simp [Upper26Finite.run, Upper26Finite.initial]
  | @skip x i j c path ih =>
    simp only [Upper26Finite.run]
    exact (step_le_skip low high _ hi hj).trans (ih hi hj)
  | @low x i j c path hbound ih =>
    have hprev := ih (by omega) hj
    have hn : (Upper26Finite.run p q y h low high x)[i*(q+1)+j]! ≠ Upper26Finite.infinity := by
      have := lt_of_le_of_lt hprev hbound
      omega
    simp only [Upper26Finite.run]
    have hstep := step_le_low (y := y) (h := h) (x := x+1) (i := i+1) (j := j) low high
      (Upper26Finite.run p q y h low high x) hi hj (by omega) (by simpa using hn)
    simp only [Nat.add_sub_cancel, lowPrice] at hstep ⊢
    omega
  | @high x i j c path hbound ih =>
    have hprev := ih hi (by omega)
    have hn : (Upper26Finite.run p q y h low high x)[i*(q+1)+j]! ≠ Upper26Finite.infinity := by
      have := lt_of_le_of_lt hprev hbound
      omega
    simp only [Upper26Finite.run]
    have hstep := step_le_high (y := y) (h := h) (x := x+1) (i := i) (j := j+1) low high
      (Upper26Finite.run p q y h low high x) hi hj (by omega) (by simpa using hn)
    simp only [Nat.add_sub_cancel, highPrice] at hstep ⊢
    omega

/-- Single-site losses are uniformly at most three capped deficits. -/
theorem single_le (a y : ℕ) : Upper26Finite.single a y ≤ 909 := by
  have deficit (z : ℕ) : (Int.ofNat (303 - z)) ≤ 303 := by
    change ((303-z : ℕ) : ℤ) ≤ ((303 : ℕ) : ℤ)
    exact_mod_cast Nat.sub_le 303 z
  have h₁ := deficit a
  have h₂ := deficit (546-a)
  have h₃ := deficit (a/2)
  have hy : 0 ≤ Int.ofNat y := Int.natCast_nonneg y
  unfold Upper26Finite.single Upper26Finite.loss
  split <;> omega

/-- Coefficients in the fixed q=15 certificate are bounded above by 4000.
The one-based index is used by the recurrence. -/
theorem coefficient15_le (i j : ℕ) (hi : i ≤ 10) (hj : j ≤ 15) :
    Upper26Finite.low15[i-1]! ≤ 4000 ∧ Upper26Finite.high15[j-1]! ≤ 4000 := by
  constructor
  · interval_cases i <;> norm_num [Upper26Finite.low15]
  · interval_cases j <;> norm_num [Upper26Finite.high15]

/-- At every admissible q=15 state, either placement adds at most four million. -/
theorem price15_le (x i j : ℕ) (hx : x ≤ 272) (hi : i ≤ 10) (hj : j ≤ 15) :
    lowPrice 80 255 Upper26Finite.low15 x i j ≤ 4000000 ∧
    highPrice 80 255 Upper26Finite.high15 x i j ≤ 4000000 := by
  obtain ⟨hlow, hhigh⟩ := coefficient15_le i j hi hj
  have hxz : (x : ℤ) ≤ 272 := by exact_mod_cast hx
  have hjz : (j : ℤ) ≤ 15 := by exact_mod_cast hj
  have hxnonneg : (0 : ℤ) ≤ x := by positivity
  have hmul1 := mul_le_mul_of_nonneg_left hlow hxnonneg
  have hmul2 := mul_le_mul_of_nonneg_left hhigh hxnonneg
  have hs1 := single_le x 80
  have hs2 := single_le (546-x) 80
  constructor
  · unfold lowPrice
    push_cast
    nlinarith
  · unfold highPrice
    push_cast
    nlinarith

/-- The q=15 sentinel cannot suppress a predecessor from any admissible path. -/
theorem path15_bounded {c : ℤ}
    (path : Path (lowPrice 80 255 Upper26Finite.low15)
      (highPrice 80 255 Upper26Finite.high15) 272 10 15 c) :
    BoundedPath (lowPrice 80 255 Upper26Finite.low15)
      (highPrice 80 255 Upper26Finite.high15) 272 10 15 c := by
  apply (path_bounded (n := 272) (p := 10) (q := 15) (K := 4000000)
    (by norm_num) (by norm_num [Upper26Finite.infinity]) ?_ path le_rfl le_rfl le_rfl).1
  intro x i j hx hi hj
  exact price15_le x i j hx hi hj

/-- Coefficients in the fixed q=16 certificate are bounded above by 4000.
The one-based index is used by the recurrence. -/
theorem coefficient16_le (i j : ℕ) (hi : i ≤ 9) (hj : j ≤ 16) :
    Upper26Finite.low16[i-1]! ≤ 4000 ∧ Upper26Finite.high16[j-1]! ≤ 4000 := by
  constructor
  · interval_cases i <;> norm_num [Upper26Finite.low16]
  · interval_cases j <;> norm_num [Upper26Finite.high16]

/-- At every admissible q=16 state, either placement adds at most four million. -/
theorem price16_le (x i j : ℕ) (hx : x ≤ 272) (hi : i ≤ 9) (hj : j ≤ 16) :
    lowPrice 0 2 Upper26Finite.low16 x i j ≤ 4000000 ∧
    highPrice 0 2 Upper26Finite.high16 x i j ≤ 4000000 := by
  obtain ⟨hlow, hhigh⟩ := coefficient16_le i j hi hj
  have hxz : (x : ℤ) ≤ 272 := by exact_mod_cast hx
  have hjz : (j : ℤ) ≤ 16 := by exact_mod_cast hj
  have hxnonneg : (0 : ℤ) ≤ x := by positivity
  have hmul1 := mul_le_mul_of_nonneg_left hlow hxnonneg
  have hmul2 := mul_le_mul_of_nonneg_left hhigh hxnonneg
  have hs1 := single_le x 0
  have hs2 := single_le (546-x) 0
  constructor
  · unfold lowPrice
    push_cast
    nlinarith
  · unfold highPrice
    push_cast
    nlinarith

/-- The q=16 sentinel cannot suppress a predecessor from any admissible path. -/
theorem path16_bounded {c : ℤ}
    (path : Path (lowPrice 0 2 Upper26Finite.low16)
      (highPrice 0 2 Upper26Finite.high16) 272 9 16 c) :
    BoundedPath (lowPrice 0 2 Upper26Finite.low16)
      (highPrice 0 2 Upper26Finite.high16) 272 9 16 c := by
  apply (path_bounded (n := 272) (p := 9) (q := 16) (K := 4000000)
    (by norm_num) (by norm_num [Upper26Finite.infinity]) ?_ path le_rfl le_rfl le_rfl).1
  intro x i j hx hi hj
  exact price16_le x i j hx hi hj

/-- The final computed value is a lower bound for every bounded full path. -/
theorem minimum_le_path {p q y h : ℕ} {low high : Array ℤ} {constant c : ℤ}
    (path : BoundedPath (lowPrice y h low) (highPrice y h high) 272 p q c) :
    Upper26Finite.minimum p q y h constant low high ≤ constant + c := by
  unfold Upper26Finite.minimum
  have bound := run_le_path path le_rfl le_rfl
  omega

/-- For the q=15 certificate, the computed minimum bounds all placement paths. -/
theorem minimum15_le_path {c : ℤ}
    (path : Path (lowPrice 80 255 Upper26Finite.low15)
      (highPrice 80 255 Upper26Finite.high15) 272 10 15 c) :
    Upper26Finite.minimum 10 15 80 255 11761860 Upper26Finite.low15 Upper26Finite.high15 ≤
      11761860 + c := by
  exact minimum_le_path (path15_bounded path)

/-- For the q=16 certificate, the computed minimum bounds all placement paths. -/
theorem minimum16_le_path {c : ℤ}
    (path : Path (lowPrice 0 2 Upper26Finite.low16)
      (highPrice 0 2 Upper26Finite.high16) 272 9 16 c) :
    Upper26Finite.minimum 9 16 0 2 92646 Upper26Finite.low16 Upper26Finite.high16 ≤
      92646 + c := by
  exact minimum_le_path (path16_bounded path)

end ClassicalSchur.Upper26DPSound
