/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.CapBase

namespace Capacity26

private theorem tag_parity (x : ℕ) : parity (tag x) = x % 2 := by
  have hl : (if x ≤ 135 then 0 else if x ≤ 272 then 1 else 2) ≤ 2 := by
    split <;> first | omega | (split <;> omega)
  unfold parity tag
  by_cases he : x % 2 = 1
  · rw [ite_eq_left he, ite_eq_left (by omega)]
    omega
  · rw [ite_eq_right he, ite_eq_right (by omega)]
    omega

private theorem tag_level (x : ℕ) :
    (level (tag x) = 0 ↔ x ≤ 135) ∧
    (level (tag x) = 1 ↔ 136 ≤ x ∧ x ≤ 272) ∧
    (level (tag x) = 2 ↔ 272 < x) ∧
    (level (tag x) < 2 ↔ x ≤ 272) := by
  by_cases h : x ≤ 135 <;> by_cases k : x ≤ 272 <;> by_cases he : x % 2 = 1 <;>
    simp [level,tag,he,h,k] <;> omega

private theorem mark_bounds (h : Bool) (p z : ℕ) :
    mark h p z ≤ 1 ∧
    (mark h p z ≠ 0 → (if h then 274 else 1) ≤ z ∧ z ≤ 545 ∧ z % 2 = p) := by
  unfold mark
  cases h <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split <;> omega


/-- Only one of x and its complement can be high. No half can be high. -/
theorem first_ok (h : Bool) (p x : ℕ) (hp : p ≤ 1)
    (hx : 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273) :
    one h p x ≤ first h p (tag x) := by
  obtain ⟨_,hl,_,hl'⟩ := tag_level x
  have mt := mark_bounds h p x
  have mc := mark_bounds h p (546-x)
  have mh := mark_bounds h p (x/2)
  have md := mark_bounds h p (2*x)
  unfold one first
  rw [tag_parity]
  cases h <;> simp only [Bool.false_eq_true, ite_false, ite_true, hl, hl'] at *
  · split <;> split <;> split <;> omega
  · split <;> split <;> split <;> omega


/-- A diagonal has no positive difference. For a mixed pair, two high hits
    require twice the smaller argument to be at most 545 − 274. -/
theorem second_ok (h : Bool) (p x y : ℕ) (hp : p ≤ 1)
    (hx : 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273) (hy : 1 ≤ y ∧ y ≤ 545 ∧ y ≠ 273) :
    two h p x y + (if x = y then extra h p else 0) ≤ second h p (tag x) (tag y) := by
  obtain ⟨lx,_,hx',bx⟩ := tag_level x
  obtain ⟨ly,_,hy',by'⟩ := tag_level y
  have ms := mark_bounds h p (x+y)
  have md := mark_bounds h p (Nat.dist x y)
  have hd : Nat.dist x y = x-y + (y-x) := rfl
  have hp' : Nat.dist x y % 2 = (x+y) % 2 := by omega
  unfold two second extra
  rw [tag_parity,tag_parity,← Nat.add_mod]
  cases h <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    false_and, true_and, ite_self, lx, ly, hx', hy', bx, by'] at *
  · repeat' split
    all_goals omega
  · split
    · omega
    · split
      · omega
      · split <;> split <;> omega

end Capacity26
