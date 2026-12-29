/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Sweep
import ClassicalSchur.TerminalK26Profiles.Sound

namespace OddAudit

private theorem small_ok {live : List (List ℕ)} {b : List ℕ} {v : ℕ}
    (ht : small live b v = true) (hn : Normal b) (hp : Possible 13 b) :
    b ∈ live := by
  unfold small at ht
  split at ht
  · simpa using ht
  · rename_i hne
    split at ht
    · rename_i hle
      exact False.elim ((Nat.not_lt_of_ge (hn v (by omega) hle)) (of_decide_eq_true ht))
    · unfold unpack at ht
      exact False.elim (bad_sound ht hp)

/-- The unprocessed prefix is visited from its largest entry to its smallest. -/
private theorem sweep_aux {live : List (List ℕ)} (r hi : ℕ) (acc : List ℕ) (t : Data)
    (xs : List ℕ) (ht : sweep live r hi acc t = true)
    (hl : xs.length = r + 1) (hr : ∀ x ∈ xs, x < hi) (hs : xs.Pairwise (· ≥ ·))
    (hn : Normal (xs.reverse ++ acc)) (hp : Possible 13 (xs.reverse ++ acc)) :
    xs.reverse ++ acc ∈ live := by
  induction r generalizing hi acc t xs with
  | zero =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have he : xs = [] := by simpa using hl
      subst xs
      rw [sweep] at ht
      have step := List.all_eq_true.mp ht x (List.mem_range.mpr (hr x (by simp)))
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hn hp ⊢
      exact small_ok step hn hp
  | succ d ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [sweep] at ht
      have step := List.all_eq_true.mp ht x (List.mem_range.mpr (hr x (by simp)))
      obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hs
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hn hp ⊢
      exact ih (x+1) (x :: acc) (t.get x) xs step (by simpa using hl)
        (fun y hy => Nat.lt_succ_of_le (hx y hy)) hxs hn hp

theorem sweep_ok {live : List (List ℕ)} {t : Data} (ht : sweep live 5 13 [] t = true)
    {b : List ℕ} (hl : b.length = 6) (hr : ∀ x ∈ b, x < 13)
    (hs : b.Pairwise (· ≤ ·)) (hn : Normal b) (hp : Possible 13 b) : b ∈ live := by
  have hrev : b.reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr hs
  simpa using sweep_aux 5 13 [] t b.reverse ht (by simpa using hl)
    (fun x hx => hr x (List.mem_reverse.mp hx)) hrev (by simpa) (by simpa)

private theorem above_aux (xs acc : List ℕ) (t : Data)
    (ht : above acc (xs.map fun x => x % 13) t = true)
    (hr : ∀ x ∈ xs, x < 39) (hp : Possible 39 (xs.reverse ++ acc)) : False := by
  induction xs generalizing acc t with
  | nil => simp [above] at ht
  | cons x xs ih =>
    have hx := hr x (by simp)
    have hi : x / 13 ∈ List.range 3 := List.mem_range.mpr (by omega)
    have hr' : ∀ y ∈ xs, y < 39 := fun y hy => hr y (List.mem_cons_of_mem _ hy)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hp
    cases xs with
    | nil =>
      simp only [List.map_cons, List.map_nil, above] at ht
      have step := List.all_eq_true.mp ht (x / 13) hi
      rw [Nat.mod_add_div] at step
      unfold unpack at step
      exact bad_sound step hp
    | cons y ys =>
      simp only [List.map_cons, above] at ht
      have step := List.all_eq_true.mp ht (x / 13) hi
      rw [Nat.mod_add_div] at step
      exact ih (x :: acc) (t.get (x / 13)) step hr' hp

theorem above_ok {t : Data} {b c : List ℕ} (ht : above [] b.reverse t = true)
    (hr : ∀ x ∈ c, x < 39) (hc : c.map (fun x => x % 13) = b)
    (hp : Possible 39 c) : False := by
  apply above_aux c.reverse [] t
  · simpa only [List.map_reverse, hc] using ht
  · exact fun x hx => hr x (List.mem_reverse.mp hx)
  · simpa using hp

end OddAudit
