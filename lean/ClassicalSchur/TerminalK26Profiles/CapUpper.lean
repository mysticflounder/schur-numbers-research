/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.CapBase

namespace Capacity26
open Finset

private theorem mono_total (A : Finset ℕ) {f g : ℕ → ℕ} (h : ∀ x ∈ A, f x ≤ g x) :
    (∑ x ∈ A, f x) ≤ ∑ x ∈ A, g x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact Nat.add_le_add (h x (mem_insert_self ..))
      (ih fun y hy => h y (mem_insert_of_mem hy))

private theorem const_total (A : Finset ℕ) (n : ℕ) :
    (∑ _x ∈ A, n) = A.card * n := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [sum_insert hx, ih, card_insert_of_notMem hx, Nat.succ_mul, Nat.add_comm]

private theorem fiber (A : Finset ℕ) (f : ℕ → ℕ) (c : ℕ) :
    occ A c * f c = ∑ x ∈ A, if tag x = c then f c else 0 := by
  rw [← sum_filter, const_total]
  rfl

private theorem grouped (A : Finset ℕ) (f : ℕ → ℕ) :
    row (occ A) f = ∑ x ∈ A, f (tag x) := by
  simp only [row, fiber, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  by_cases ho : x % 2 = 1 <;> by_cases hs : x ≤ 135 <;> by_cases hl : x ≤ 272 <;>
    simp [tag, ho, hs, hl]

theorem occ_sum (A : Finset ℕ) :
    occ A 0 + occ A 1 + occ A 2 + occ A 3 + occ A 4 + occ A 5 = A.card := by
  simpa only [row, const_total, Nat.mul_one] using grouped A (fun _ => 1)

private theorem diagonal (A : Finset ℕ) (n x : ℕ) (hx : x ∈ A) :
    (∑ y ∈ A, if x = y then n else 0) = n := by
  have hfilter : (A.filter fun y => x = y) = {x} := by
    ext y
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => h.2.symm, fun e => ⟨e.symm ▸ hx, e.symm⟩⟩
  rw [← sum_filter, hfilter, sum_singleton]

theorem upper (A : Finset ℕ) (h : Bool) (p : ℕ)
    (h1 : ∀ x ∈ A, one h p x ≤ first h p (tag x))
    (h2 : ∀ x ∈ A, ∀ y ∈ A, two h p x y + (if x = y then extra h p else 0) ≤
      second h p (tag x) (tag y)) :
    hits h p A + A.card * extra h p ≤ bound h p (occ A) := by
  unfold hits bound
  rw [Nat.add_assoc, grouped, grouped]
  refine Nat.add_le_add (mono_total A h1) ?_
  rw [← const_total, ← sum_add_distrib]
  refine mono_total A ?_
  intro x hx
  rw [grouped]
  have hrow := mono_total A (h2 x hx)
  rw [sum_add_distrib, diagonal A (extra h p) x hx] at hrow
  exact hrow

end Capacity26

#check Capacity26.occ_sum
#check Capacity26.upper
