/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.OddTest

namespace OddAudit

private theorem list_range_sum (w : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map w).sum = ∑ z ∈ Finset.range n, w z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private theorem residue_sum_le (f : ℕ → ℕ) (a : List ℕ) (p limit : ℕ)
    (h : ∀ x ∈ a, f x % p ≤ limit) :
    (a.map f).sum % p ≤ a.length * limit := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx := h x (by simp)
    have ha := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.map_cons, List.sum_cons, Nat.add_mod, List.length_cons, Nat.succ_mul,
      Nat.add_comm (a.length * limit) limit]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add hx ha)

/-- The tested residue exceeds what nineteen bounded payments can supply. -/
theorem bad_sound {n : ℕ} {b : List ℕ} {code p limit : ℕ}
    (ht : bad n b code p limit = true) (h : Possible n b) : False := by
  obtain ⟨a, ha, hr, hw⟩ := h
  simp only [bad, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  have bound := residue_sum_le (pay n b code) a p limit (fun x hx => ht.2 x (hr x hx))
  rw [ha] at bound
  have ident := hw (weight code)
  rw [← list_range_sum] at ident
  have impossible := ht.1.2
  rw [ident, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left] at impossible
  exact (Nat.not_lt_of_ge bound) impossible

end OddAudit
