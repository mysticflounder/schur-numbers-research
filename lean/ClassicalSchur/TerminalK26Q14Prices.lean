/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Q14Data
import ClassicalSchur.Terminal710Fits

/-! Every quota used by the generated checker is recomputed in the kernel. -/
namespace ClassicalSchur.TerminalK26Q14
open ClassicalSchur.Terminal710
open Finset

noncomputable def tally (p m n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i v =>
    Nat.add v (cond (or (Nat.beq i 273) (Nat.beq i 0)) 0 (price p m i))) n

noncomputable def checkRow (x : Nat) : Bool :=
  force (mask x) fun m => force (parity x) fun p =>
    or (Nat.beq (quota x) 0) (Nat.ble (quota x) (tally p m 546))

noncomputable def checkRows (t n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i v => and v (checkRow (entry t i))) n

theorem checked : checkRows db 2048 = true := by
  decide +kernel

theorem tally_eq (p m n : Nat) :
    tally p m n = ∑ i ∈ ((range n).erase 273).erase 0, price p m i := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    change tally p m n + (bif (n == 273 || n == 0) then 0 else price p m n) = _
    rw [ih, range_add_one]
    by_cases he : n = 273
    · subst n
      simp
    · by_cases hn : n = 0
      · subst n
        simp
      · rw [erase_insert_of_ne he, erase_insert_of_ne hn, sum_insert (by simp)]
        simp [he, hn, Nat.add_comm]

theorem quota_le (i : Nat) (hi : i < 2048) :
    quota (entry db i) ≤ ∑ z ∈ (Icc 1 545).erase 273,
      price (parity (entry db i)) (mask (entry db i)) z := by
  have aux (n : Nat) (h : checkRows db n = true) (j : Nat) (hj : j < n) :
      checkRow (entry db j) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (checkRows db n && checkRow (entry db n)) = true at h
      rw [Bool.and_eq_true] at h
      by_cases hnj : n = j
      · exact hnj ▸ h.2
      · exact ih h.1 (by omega)
  have h := aux 2048 checked i hi
  have force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
  simp only [checkRow, force_eq, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  have H : ((range 546).erase 273).erase 0 = (Icc 1 545).erase 273 := by
    ext x
    simp
    omega
  rcases h with h | h
  · rw [h]
    exact Nat.zero_le _
  rwa [tally_eq, H] at h

end ClassicalSchur.TerminalK26Q14
