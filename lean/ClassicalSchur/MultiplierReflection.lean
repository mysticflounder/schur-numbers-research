/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.MultiplierException
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Multiplier orbits modulo reflection

On the nonzero residues modulo `m`, the representative of the reflection
class of `x` is `min x (m - x)`. An orbit of the induced multiplier on these
classes admits a fully palindromic colouring with a given starting colour
precisely when the corresponding power of the colour permutation fixes it.
-/

namespace ClassicalSchur

open Function

/-- The smaller member of the pair consisting of a residue and its reflection. -/
def reflectionRepresentative (m x : ℕ) : ℕ := min x (m - x)

/-- Multiply a residue by `a` modulo `m` and take its reflection representative. -/
def reflectedMultiplier (m a x : ℕ) : ℕ := reflectionRepresentative m (a * x % m)

private theorem reflectionRepresentative_reflect {m x : ℕ} (hx : x ≤ m) :
    reflectionRepresentative m (m - x) = reflectionRepresentative m x := by
  unfold reflectionRepresentative
  rw [show m - (m - x) = x by omega, min_comm]

private theorem reflectionRepresentative_eq_self {m x : ℕ} (hx : 2 * x ≤ m) :
    reflectionRepresentative m x = x :=
  min_eq_left (by omega)

private theorem color_reflectionRepresentative {k m x : ℕ} {c : ℕ → Fin k}
    (hp : FullyPalindromic (m - 1) c) (hx : 0 < x) (hxm : x < m) :
    c (reflectionRepresentative m x) = c x := by
  by_cases h : x ≤ m - x
  · rw [reflectionRepresentative, min_eq_left h]
  · rw [reflectionRepresentative, min_eq_right (by omega)]
    simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using (hp x (by omega) (by omega)).symm

private theorem multiplier_mod_pos {m a x : ℕ} (ha : a.Coprime m) (hx : 0 < x)
    (hxm : x < m) : 0 < a * x % m := by
  by_contra! hz
  exact Nat.not_dvd_of_pos_of_lt hx hxm
    (ha.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (by omega)))

/-- Multiplication by a unit carries a pair of nonzero reflected residues to
another pair of reflected residues. -/
theorem multiplier_mod_reflect {m a x : ℕ} (ha : a.Coprime m) (hx : 0 < x)
    (hxm : x < m) : a * (m - x) % m = m - a * x % m := by
  have hy := multiplier_mod_pos ha hx hxm
  have hz := multiplier_mod_pos ha (x := m - x) (by omega) (by omega)
  have hylt := Nat.mod_lt (a * x) (show 0 < m by omega)
  have hzlt := Nat.mod_lt (a * (m - x)) (show 0 < m by omega)
  have hsum : (a * x % m + a * (m - x) % m) % m = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_of_le hxm.le, Nat.mul_mod_left]
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hsum
  have ht_pos : 0 < t := by
    by_contra! h
    have ht0 : t = 0 := by omega
    simp [ht0] at ht
    omega
  have ht_lt : t < 2 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left m h
    omega
  have ht_one : t = 1 := by omega
  rw [ht_one, Nat.mul_one] at ht
  omega

/-- Either member of a reflection pair gives the same multiplier image in
the quotient by reflection. -/
theorem reflectedMultiplier_reflectionRepresentative {m a x : ℕ} (ha : a.Coprime m)
    (hx : 0 < x) (hxm : x < m) :
    reflectedMultiplier m a (reflectionRepresentative m x) = reflectedMultiplier m a x := by
  by_cases h : x ≤ m - x
  · have hrep : reflectionRepresentative m x = x := min_eq_left h
    rw [hrep]
  · have hrep : reflectionRepresentative m x = m - x := min_eq_right (by omega)
    rw [hrep, reflectedMultiplier, reflectedMultiplier, multiplier_mod_reflect ha hx hxm]
    exact reflectionRepresentative_reflect (Nat.mod_lt _ (by omega)).le

private theorem reflectedMultiplier_bounds {m a x : ℕ} (ha : a.Coprime m) (hx : 0 < x)
    (hxm : x < m) : 0 < reflectedMultiplier m a x ∧ 2 * reflectedMultiplier m a x ≤ m := by
  have hmod := Nat.mod_lt (a * x) (show 0 < m by omega)
  change 0 < min (a * x % m) (m - a * x % m) ∧
    2 * min (a * x % m) (m - a * x % m) ≤ m
  refine ⟨lt_min (multiplier_mod_pos ha hx hxm) (by omega), ?_⟩
  have hle₁ := min_le_left (a * x % m) (m - a * x % m)
  have hle₂ := min_le_right (a * x % m) (m - a * x % m)
  omega

private theorem reflectedMultiplier_iterate_bounds {m a x : ℕ} (ha : a.Coprime m)
    (hx : 0 < x) (hxm : 2 * x ≤ m) (n : ℕ) :
    0 < (reflectedMultiplier m a)^[n] x ∧ 2 * (reflectedMultiplier m a)^[n] x ≤ m := by
  induction n with
  | zero => exact ⟨hx, hxm⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    exact reflectedMultiplier_bounds ha ih.1 (by have := ih.2; omega)

private theorem reflectionRepresentative_eq_or_eq_reflect {m x y : ℕ} (hx : x ≤ m)
    (hy : y ≤ m) (h : reflectionRepresentative m x = reflectionRepresentative m y) :
    x = y ∨ x = m - y := by
  simp only [reflectionRepresentative, min_def] at h
  split at h <;> split at h <;> omega

private theorem reflectedMultiplier_injOn {m a : ℕ} (ha : a.Coprime m) :
    Set.InjOn (reflectedMultiplier m a) {x | 0 < x ∧ 2 * x ≤ m} := by
  intro x hx y hy hxy
  change 0 < x ∧ 2 * x ≤ m at hx
  change 0 < y ∧ 2 * y ≤ m at hy
  have hxl : x < m := by omega
  have hyl : y < m := by omega
  have hm : 0 < m := by omega
  have hcancel {u v : ℕ} (hu : u < m) (hv : v < m) (h : a * u % m = a * v % m) :
      u = v := by
    have hmod := Nat.ModEq.cancel_left_of_coprime ha.symm.gcd_eq_one h
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hmod
  rcases reflectionRepresentative_eq_or_eq_reflect (Nat.mod_lt _ hm).le
      (Nat.mod_lt _ hm).le hxy with h | h
  · exact hcancel hxl hyl h
  · rw [← multiplier_mod_reflect ha hy.1 hyl] at h
    have h' := hcancel hxl (show m - y < m by omega) h
    omega

/-- Every nonzero reflection class lies on a cycle of the reflected
multiplier when the multiplier is a unit. -/
theorem reflectedMultiplier_minimalPeriod_pos {m a x : ℕ} (ha : a.Coprime m)
    (hx : 0 < x) (hxm : 2 * x ≤ m) : 0 < minimalPeriod (reflectedMultiplier m a) x := by
  let D := {y : ℕ // 0 < y ∧ 2 * y ≤ m}
  let : Finite D := Finite.of_injective (fun y : D =>
    (⟨y.1, by have := y.2.2; omega⟩ : Fin (m + 1))) (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  let f (y : D) : D := ⟨reflectedMultiplier m a y.1,
    reflectedMultiplier_bounds ha y.2.1 (by have := y.2.1; have := y.2.2; omega)⟩
  have hf : Injective f := fun x y h => Subtype.ext <|
    reflectedMultiplier_injOn ha x.2 y.2 (congrArg Subtype.val h)
  obtain ⟨n, hn, hperiod⟩ := hf.mem_periodicPts (⟨x, hx, hxm⟩ : D)
  have hsem : Semiconj (fun y : D => y.1) f (reflectedMultiplier m a) := fun _ => rfl
  exact (hperiod.map hsem).minimalPeriod_pos hn

/-- A starting colour extends to a fully palindromic colouring satisfying
the multiplier rule on both members of every reflection pair in the orbit
precisely when the corresponding power of the permutation fixes the colour. -/
theorem exists_reflected_multiplier_orbit_coloring_iff {k m a x : ℕ}
    (ha : a.Coprime m) (hx : 0 < x) (hxm : 2 * x ≤ m)
    (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (∃ c : ℕ → Fin k, FullyPalindromic (m - 1) c ∧ c x = i ∧
      ∀ y, 0 < y → y < m → reflectionRepresentative m y ∈
        Set.range (fun n : ℕ => (reflectedMultiplier m a)^[n] x) →
        c (a * y % m) = σ (c y)) ↔ (σ ^ minimalPeriod (reflectedMultiplier m a) x) i = i := by
  let f := reflectedMultiplier m a
  have hℓ := reflectedMultiplier_minimalPeriod_pos ha hx hxm
  constructor
  · rintro ⟨c, hp, hc, step⟩
    apply (exists_orbit_coloring_iff f x hℓ σ i).mp
    refine ⟨c, hc, ?_⟩
    rintro _ ⟨n, rfl⟩
    have ⟨hn, hnm⟩ := reflectedMultiplier_iterate_bounds ha hx hxm n
    have hnlt : f^[n] x < m := by
      change 0 < f^[n] x at hn
      change 2 * f^[n] x ≤ m at hnm
      omega
    have hm : 0 < m := by omega
    have hrep : reflectionRepresentative m (f^[n] x) = f^[n] x :=
      reflectionRepresentative_eq_self hnm
    refine (color_reflectionRepresentative hp (multiplier_mod_pos ha hn hnlt)
      (Nat.mod_lt _ hm)).trans (step _ hn hnlt ?_)
    rw [hrep]
    exact ⟨n, rfl⟩
  · intro hi
    obtain ⟨c, hc, step⟩ := (exists_orbit_coloring_iff f x hℓ σ i).mpr hi
    refine ⟨fun y => c (reflectionRepresentative m y), ?_, ?_, ?_⟩
    · intro y _ hy
      have hm : 1 ≤ m := by omega
      dsimp only
      rw [Nat.sub_add_cancel hm, reflectionRepresentative_reflect (by omega)]
    · simpa only [reflectionRepresentative_eq_self hxm] using hc
    · intro y hy hym horbit
      exact (congrArg c (reflectedMultiplier_reflectionRepresentative ha hy hym).symm).trans
        (step _ horbit)

end ClassicalSchur
