/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# A single multiplier exception and colour orbits

The multiplier rule compares the colours of a nonzero residue and its
image modulo `m`. At an even modulus an odd multiplier fixes the midpoint,
so a colour permutation with no fixed colour forces a defect there. On an
orbit where the multiplier rule holds at every point, the available starting
colours are exactly those fixed by the corresponding power of the colour
permutation.
-/

namespace ClassicalSchur

open Function

/-- The colour permutation transports the colour of every nonzero residue
under multiplication by `a`, with a possible exception at `e`. -/
def MultiplierExcept {k : ℕ} (m a e : ℕ) (σ : Equiv.Perm (Fin k)) (c : ℕ → Fin k) : Prop :=
  ∀ x, 0 < x → x < m → x ≠ e → c (a * x % m) = σ (c x)

/-- Multiplication by an odd number fixes the midpoint of a positive even modulus. -/
theorem multiplier_mod_midpoint {m a : ℕ} (hm : 1 < m) (hme : Even m) (ha : Odd a) :
    a * (m / 2) % m = m / 2 := by
  obtain ⟨t, ht⟩ := hme
  obtain ⟨s, hs⟩ := ha
  have hmid : m / 2 = t := by omega
  have htlt : t < 2 * t := by omega
  rw [hmid, hs, show m = 2 * t by omega]
  rw [show (2 * s + 1) * t = t + (2 * t) * s by ring, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt htlt

/-- A point fixed by multiplication must be the exception when the
colour permutation has no fixed colour. -/
theorem eq_exception_of_multiplier_fixed {k m a e : ℕ} {σ : Equiv.Perm (Fin k)}
    {c : ℕ → Fin k} (h : MultiplierExcept m a e σ c) (hσ : ∀ i, σ i ≠ i)
    {x : ℕ} (hx : 0 < x) (hxm : x < m) (hfixed : a * x % m = x) : x = e := by
  by_contra hxe
  exact hσ (c x) ((h x hx hxm hxe).symm.trans (congrArg c hfixed))

/-- If the possible exception is a multiplier fixed point and the colour
permutation has no fixed colour, precisely the exception is a defect. -/
theorem multiplierExcept_defect_iff {k m a e : ℕ} {σ : Equiv.Perm (Fin k)}
    {c : ℕ → Fin k} (h : MultiplierExcept m a e σ c) (hfixed : a * e % m = e)
    (hσ : ∀ i, σ i ≠ i) {x : ℕ} (hx : 0 < x) (hxm : x < m) :
    (c (a * x % m) ≠ σ (c x)) ↔ x = e := by
  constructor
  · intro hd
    by_contra hxe
    exact hd (h x hx hxm hxe)
  · intro hxe heq
    subst x
    exact hσ (c e) (heq.symm.trans (congrArg c hfixed))

/-- The midpoint is the forced exception for an odd multiplier on a positive
even modulus when the colour permutation has no fixed colour. -/
theorem multiplierExcept_eq_midpoint {k m a e : ℕ} {σ : Equiv.Perm (Fin k)}
    {c : ℕ → Fin k} (h : MultiplierExcept m a e σ c) (hm : 1 < m)
    (hme : Even m) (ha : Odd a) (hσ : ∀ i, σ i ≠ i) : e = m / 2 :=
  (eq_exception_of_multiplier_fixed h hσ (by omega) (by omega)
    (multiplier_mod_midpoint hm hme ha)).symm

/-- A residue mapped to its reflection also forces an exception in a fully
palindromic colouring when the colour permutation has no fixed colour. -/
theorem eq_exception_of_multiplier_reflected {k m a e : ℕ} {σ : Equiv.Perm (Fin k)}
    {c : ℕ → Fin k} (h : MultiplierExcept m a e σ c)
    (hp : FullyPalindromic (m - 1) c) (hσ : ∀ i, σ i ≠ i)
    {x : ℕ} (hx : 0 < x) (hxm : x < m) (hreflect : a * x % m = m - x) : x = e := by
  have hcx : c x = c (m - x) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hp x (by omega) (by omega)
  by_contra hxe
  exact hσ (c x) ((h x hx hxm hxe).symm.trans ((congrArg c hreflect).trans hcx.symm))

/-- On a cycle of positive length `ℓ`, a starting colour extends around the
cycle precisely when it is fixed by `σ ^ ℓ`. The last step wraps to index `0`. -/
theorem exists_cycle_coloring_iff {k ℓ : ℕ} (hℓ : 0 < ℓ) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (∃ c : Fin ℓ → Fin k, c ⟨0, hℓ⟩ = i ∧
      ∀ j, c ⟨(j.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ = σ (c j)) ↔ (σ ^ ℓ) i = i := by
  let s (n : ℕ) : Fin ℓ := ⟨n % ℓ, Nat.mod_lt _ hℓ⟩
  have hs (n : ℕ) : s (n + 1) = ⟨((s n).val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := by
    apply Fin.ext
    exact (Nat.mod_add_mod n ℓ 1).symm
  simp only [Equiv.Perm.coe_pow]
  constructor
  · rintro ⟨c, hc, step⟩
    have iter (n : ℕ) : c (s n) = (σ : Fin k → Fin k)^[n] i := by
      induction n with
      | zero => simpa [s] using hc
      | succ n ih => rw [hs, step, ih, iterate_succ_apply']
    have hlast : s ℓ = ⟨0, hℓ⟩ := Fin.ext (Nat.mod_self ℓ)
    exact (iter ℓ).symm.trans ((congrArg c hlast).trans hc)
  · intro hi
    refine ⟨fun j => (σ : Fin k → Fin k)^[j.val] i, rfl, fun j => ?_⟩
    have hperiod : IsPeriodicPt (σ : Fin k → Fin k) ℓ i := hi
    exact (hperiod.iterate_mod_apply _).trans (iterate_succ_apply' _ _ _)

/-- For a periodic point `x`, a starting colour extends to a colouring of its
orbit precisely when `σ` to the power of the orbit length fixes it. The
colouring can be assigned arbitrarily outside the orbit. -/
theorem exists_orbit_coloring_iff {α : Type*} {k : ℕ} (f : α → α) (x : α)
    (hℓ : 0 < minimalPeriod f x) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (∃ c : α → Fin k, c x = i ∧ ∀ y ∈ Set.range (fun n : ℕ => f^[n] x),
      c (f y) = σ (c y)) ↔ (σ ^ minimalPeriod f x) i = i := by
  simp only [Equiv.Perm.coe_pow]
  constructor
  · rintro ⟨c, hc, step⟩
    have iter (n : ℕ) : c (f^[n] x) = (σ : Fin k → Fin k)^[n] i := by
      induction n with
      | zero => exact hc
      | succ n ih => rw [iterate_succ_apply', step _ ⟨n, rfl⟩, ih, iterate_succ_apply']
    exact (iter _).symm.trans ((congrArg c iterate_minimalPeriod).trans hc)
  · intro hi
    classical
    let ℓ := minimalPeriod f x
    let orbit := Set.range (fun n : ℕ => f^[n] x)
    have hperiod : IsPeriodicPt (σ : Fin k → Fin k) ℓ i := hi
    let c (y : α) : Fin k :=
      if hy : y ∈ orbit then (σ : Fin k → Fin k)^[Classical.choose hy] i else i
    have iter (n : ℕ) : c (f^[n] x) = (σ : Fin k → Fin k)^[n] i := by
      have hy : f^[n] x ∈ orbit := ⟨n, rfl⟩
      have hindex : f^[Classical.choose hy] x = f^[n] x := Classical.choose_spec hy
      have hmod : Classical.choose hy % ℓ = n % ℓ := by
        apply (iterate_eq_iterate_iff_of_lt_minimalPeriod
          (Nat.mod_lt _ hℓ) (Nat.mod_lt _ hℓ)).mp
        simpa only [iterate_mod_minimalPeriod_eq] using hindex
      dsimp only [c]
      rw [dite_eq_left hy, ← hperiod.iterate_mod_apply (Classical.choose hy), hmod,
        hperiod.iterate_mod_apply n]
    refine ⟨c, iter 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [← iterate_succ_apply' f n x, iter, iter, iterate_succ_apply']

end ClassicalSchur
