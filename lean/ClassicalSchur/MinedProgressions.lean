/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Midpoint

/-! Distance-triangle and colour-class transversal forms of Schur colouring.
The residue indicator is an additive solution on suitable sets. -/

namespace ClassicalSchur.MinedProgressions

/-- A colouring gives no monochromatic distance triangle on [0,N]. -/
def TriangleFree {k : ℕ} (N : ℕ) (c : ℕ → Fin k) : Prop :=
  ∀ a b d : ℕ, a ≤ N → b ≤ N → d ≤ N → a ≠ b → a ≠ d → b ≠ d →
    c (Nat.dist a b) = c (Nat.dist a d) →
    c (Nat.dist a d) ≠ c (Nat.dist b d)

/-- Difference colouring on [0,N] is triangle-free in both directions. -/
theorem schurColoring_triangleFree {k N : ℕ} {c : ℕ → Fin k} :
    SchurColoring N c ↔ TriangleFree N c := by
  constructor
  · intro hc a b d ha hb hd hab had hbd h1 h2
    exact hc.not_mono ha hb hd hab had hbd h1 h2
  · intro h x y hx hy hxy e e'
    have h' := h 0 x (x+y) (by omega) (by omega) hxy (by omega) (by omega) (by omega)
    have hdist1 : Nat.dist 0 x = x := by simp [Nat.dist]
    have hdist2 : Nat.dist 0 (x+y) = x+y := by simp [Nat.dist]
    have hdist3 : Nat.dist x (x+y) = y := by simp [Nat.dist]
    rw [hdist1, hdist2, hdist3] at h'
    exact h' e'.symm (e'.trans e)

/-- Every sum-free class in a proper colouring is a transversal of any
subset that does not admit a cover by the remaining colours. -/
theorem color_class_meets_noCover {k N : ℕ} {c : ℕ → Fin (k+1)}
    (hc : SchurColoring N c) (X : Set ℕ) (hX : X ⊆ Set.Icc 1 N)
    (hno : ¬ CoveredBySumFree X k) (a : Fin (k+1)) :
    ∃ x ∈ X, c x = a := by
  classical
  by_contra! h
  apply hno
  let C : Fin k → Set ℕ := fun i => {x | x ∈ X ∧ c x = a.succAbove i}
  refine ⟨C, ?_, ?_⟩
  · intro i x hx y hy hz
    obtain ⟨hxX, hxc⟩ := hx
    obtain ⟨hyX, hyc⟩ := hy
    obtain ⟨hzX, hzc⟩ := hz
    exact hc x y (hX hxX).1 (hX hyX).1 (hX hzX).2 (hxc.trans hyc.symm) (hzc.trans hxc.symm)
  · intro x hx
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (h x hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi.symm⟩

/-- A sum-preserving image of a set without a sum-free cover also has no
such cover, even when the map is not injective. -/
theorem no_cover_of_sum_preserving {Q : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hf : ∀ x ∈ Q, ∀ y ∈ Q, x+y ∈ Q → f x + f y = f (x+y))
    (hQ : ¬ CoveredBySumFree Q k) :
    ¬ CoveredBySumFree (Q.image f) k := by
  rintro ⟨C, hfree, hcover⟩
  apply hQ
  refine ⟨fun i => {x | x ∈ Q ∧ f x ∈ C i}, ?_, ?_⟩
  · intro i x hx y hy hxy
    exact hfree i (f x) hx.2 (f y) hy.2 (by rw [hf x hx.1 y hy.1 hxy.1]; exact hxy.2)
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Finset.mem_image_of_mem f hx))
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩

/-- Positive combinations of two natural-valued additive solutions inherit
the uncolourability of Q. Their values are positive if the two solutions do
not vanish simultaneously at any site. -/
theorem positive_sum_solution_no_cover {Q : Finset ℕ} {u v : ℕ → ℕ} {k a b : ℕ}
    (hu : ∀ x ∈ Q, ∀ y ∈ Q, x+y ∈ Q → u x + u y = u (x+y))
    (hv : ∀ x ∈ Q, ∀ y ∈ Q, x+y ∈ Q → v x + v y = v (x+y))
    (hpos : ∀ x ∈ Q, 0 < u x + v x) (ha : 0 < a) (hb : 0 < b)
    (hQ : ¬ CoveredBySumFree Q k) :
    (∀ x ∈ Q, 0 < a * u x + b * v x) ∧
    ¬ CoveredBySumFree (Q.image fun x => a * u x + b * v x) k := by
  constructor
  · intro x hx
    have h := hpos x hx
    nlinarith
  · apply no_cover_of_sum_preserving _ hQ
    intro x hx y hy hxy
    rw [← hu x hx y hy hxy, ← hv x hx y hy hxy]
    ring

/-- Indicator of a nonzero residue class modulo three. -/
def residueIndicator (r x : ℕ) : ℚ := if x % 3 = r then 1 else 0

/-- When the sites use only residue 0 and one nonzero residue, the
indicator solves every sum equation supported on those sites. -/
theorem residue_indicator_add {Q : Set ℕ} {r : ℕ}
    (hr : r = 1 ∨ r = 2)
    (hQ : ∀ x ∈ Q, x % 3 = 0 ∨ x % 3 = r)
    {x y : ℕ} (hx : x ∈ Q) (hy : y ∈ Q) (hz : x+y ∈ Q) :
    residueIndicator r x + residueIndicator r y = residueIndicator r (x+y) := by
  have hx' := hQ x hx
  have hy' := hQ y hy
  have hz' := hQ (x+y) hz
  unfold residueIndicator
  split_ifs <;> norm_num at * <;> omega

/-- Under positive witnesses in both residue classes, the indicator and
identity are linearly independent on Q over the rationals. -/
theorem residue_indicator_independent {Q : Set ℕ} {r : ℕ}
    (hr : r = 1 ∨ r = 2)
    (u v : ℕ) (hu : u ∈ Q) (hv : v ∈ Q) (hpos : 0 < u)
    (hu0 : u % 3 = 0) (hvr : v % 3 = r) (a b : ℚ)
    (h : ∀ x ∈ Q, a * x + b * residueIndicator r x = 0) :
    a = 0 ∧ b = 0 := by
  have huR : residueIndicator r u = 0 := by
    have : 0 ≠ r := by omega
    simp [residueIndicator, hu0, this]
  have hvR : residueIndicator r v = 1 := by simp [residueIndicator, hvr]
  have ha := h u hu
  rw [huR] at ha
  simp only [mul_zero, add_zero] at ha
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right huq
  have hb := h v hv
  rw [hvR, ha0] at hb
  exact ⟨ha0, by simpa using hb⟩

/-- On the two-point set {3,6}, every additive solution is determined
by its value at 3. In particular its solution space is not two-dimensional. -/
theorem solution_three_six_determined (f : ℕ → ℚ)
    (hf : ∀ x ∈ ({3,6} : Finset ℕ), ∀ y ∈ ({3,6} : Finset ℕ),
      x+y ∈ ({3,6} : Finset ℕ) → f x + f y = f (x+y))
    {x : ℕ} (hx : x ∈ ({3,6} : Finset ℕ)) :
    f x = (x : ℚ) * (f 3 / 3) := by
  have h : f 3 + f 3 = f 6 := by simpa using hf 3 (by decide) 3 (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> norm_num <;> linarith

end ClassicalSchur.MinedProgressions
