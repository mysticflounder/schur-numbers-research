/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.OddBase
import Mathlib.Data.Nat.Find

namespace OddAudit

open Finset

private def dil (u x : ℕ) : ℕ := u * x % 39

private theorem dil_lt (u x : ℕ) : dil u x < 39 :=
  Nat.mod_lt _ (by decide)

private theorem dil_mod (u x : ℕ) : dil u (x % 39) = dil u x :=
  Nat.mul_mod_mod _ _ _

private theorem dil_add (u x y : ℕ) :
    dil u (x + y) = (dil u x + dil u y) % 39 := by
  unfold dil
  rw [Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem dil_zero (u : ℕ) : dil u 0 = 0 := by
  simp [dil]

private theorem dil_neg (u x : ℕ) (hx : x < 39) :
    dil u ((39 - x) % 39) = (39 - dil u x) % 39 := by
  rw [dil_mod]
  have hs : (dil u (39 - x) + dil u x) % 39 = 0 := by
    rw [← dil_add, Nat.sub_add_cancel hx.le]
    simp [dil]
  have h₁ := dil_lt u (39 - x)
  have h₂ := dil_lt u x
  omega

private theorem dil_plus (u x y : ℕ) :
    dil u ((x + 2*y) % 39) = (dil u x + 2*dil u y) % 39 := by
  have dbl (t : ℕ) : 2*t = t+t := by omega
  rw [dil_mod, dil_add, dbl, dil_add, Nat.add_mod_mod, dbl]

private theorem dil_minus (u x y : ℕ) (hy : y < 39) :
    dil u ((x + 2*39 - 2*y) % 39) = (dil u x + 2*39 - 2*dil u y) % 39 := by
  rw [show x + 2*39 - 2*y = x + 2*(39-y) by omega, dil_plus]
  have h := dil_neg u y hy
  rw [dil_mod] at h
  rw [h]
  have h' := dil_lt u y
  omega

private theorem dil_cancel {u v : ℕ} (huv : v*u % 39 = 1) (x : ℕ) (hx : x < 39) :
    dil v (dil u x) = x := by
  unfold dil
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, huv, one_mul, Nat.mod_eq_of_lt hx]

private theorem dil_sum {u v : ℕ} (huv : v*u % 39 = 1) (w : ℕ → ℕ) :
    (∑ z ∈ range 39, w (dil u z)) = ∑ z ∈ range 39, w z := by
  refine sum_bij' (fun z _ => dil u z) (fun z _ => dil v z)
    (fun z _ => mem_range.mpr (dil_lt u z)) (fun z _ => mem_range.mpr (dil_lt v z))
    (fun z hz => dil_cancel huv z (mem_range.mp hz)) ?_ (fun _ _ => rfl)
  exact fun z hz => dil_cancel (by rw [Nat.mul_comm]; exact huv) z (mem_range.mp hz)

private theorem dil_mem (u : ℕ) (b : List ℕ) : ∀ y ∈ b.map (dil u), y < 39 :=
  List.forall_mem_map.mpr fun y _ => dil_lt u y

private theorem dil_possible {b : List ℕ} (hr : ∀ y ∈ b, y < 39)
    (h : Possible 39 b) {u v : ℕ} (huv : v*u % 39 = 1) :
    Possible 39 (b.map (dil u)) := by
  obtain ⟨a, ha, hra, hw⟩ := h
  refine ⟨a.map (dil u), by simpa using ha, dil_mem u a, ?_⟩
  intro w
  have e := hw (fun x => w (dil u x))
  rw [dil_sum huv w, dil_zero] at e
  simp only [List.map_map, Function.comp_def]
  refine e.trans ?_
  refine congrArg₂ Nat.add (congrArg (w 0 + ·) ?_) ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    rw [dil_neg u y (hr y hy)]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    rw [dil_neg u x (hra x hx)]
    refine congrArg (Nat.add _) ?_
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    rw [dil_plus, dil_minus u x y (hr y hy)]

-- Each nonzero residue mod 13 lifts to a unit mod 39 by avoiding multiples of 3.
private def liftUnit (u : ℕ) := if u % 3 = 0 then u + 13 else u

private theorem lift_inverse : ∀ u : Fin 13, 1 ≤ u.val →
    ∃ v : Fin 39, v.val * liftUnit u.val % 39 = 1 := by
  decide +kernel

private theorem dil_cost (u : ℕ) (b : List ℕ) :
    cost 1 ((b.map (dil (liftUnit u))).map fun y => y % 13) =
    cost u (b.map fun y => y % 13) := by
  have hu : liftUnit u % 13 = u % 13 := by unfold liftUnit; split <;> omega
  simp only [cost, List.map_map, Function.comp_def, one_mul, Nat.mod_mod]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  unfold dil
  rw [Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 39), ← Nat.mod_mul_mod, hu,
      Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- Minimize the projected cost over admissible six-entry lists. -/
theorem normalize_odd {b : List ℕ} (hb : b.length = 6) (hr : ∀ y ∈ b, y < 39)
    (h : Possible 39 b) :
    ∃ c : List ℕ, c.length = 6 ∧ (∀ y ∈ c, y < 39) ∧ Possible 39 c ∧
      Normal (c.map fun y => y % 13) := by
  classical
  let P := fun m : ℕ => ∃ c : List ℕ, c.length = 6 ∧ (∀ y ∈ c, y < 39) ∧
    Possible 39 c ∧ cost 1 (c.map fun y => y % 13) = m
  have existsCost : ∃ m, P m := ⟨_, b, hb, hr, h, rfl⟩
  obtain ⟨c, hc, hrc, hp, eq⟩ := Nat.find_spec existsCost
  refine ⟨c, hc, hrc, hp, ?_⟩
  intro u h₁ h₂
  obtain ⟨v, hv⟩ := lift_inverse ⟨u, by omega⟩ h₁
  rw [eq]
  apply Nat.find_min' existsCost
  exact ⟨c.map (dil (liftUnit u)), by simpa using hc, dil_mem _ c,
    dil_possible hrc hp hv, dil_cost u c⟩


end OddAudit
