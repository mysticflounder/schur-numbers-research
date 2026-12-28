/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-! Uniqueness of a labelled representative in a small Hamming ball. -/

namespace ClassicalSchur.LocalCounting

open Finset

variable {X C : Type*} [Fintype X] [DecidableEq C]

def colourClass (w : X → C) (a : C) : Finset X := univ.filter (fun x => w x = a)

/-- Every original colour still occurs after fewer changes than its class size. -/
theorem retains_colour (w v : X → C) (a : C)
    (h : hammingDist w v < (colourClass w a).card) :
    ∃ x, w x = a ∧ v x = a := by
  classical
  by_contra! hn
  have hs : colourClass w a ⊆ univ.filter (fun x => w x ≠ v x) := by
    intro x hx
    have hw : w x = a := (mem_filter.mp hx).2
    simp only [mem_filter, mem_univ, true_and]
    intro e
    exact hn x hw (e.symm.trans hw)
  have := card_le_card hs
  simp only [hammingDist] at h
  omega

/-- A nonidentity renaming moves the full colour classes of two colours. -/
theorem perm_distance_lower (w : X → C) (s : ℕ)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (σ : Equiv.Perm C)
    (hσ : σ ≠ Equiv.refl C) :
    2*s ≤ hammingDist w (σ ∘ w) := by
  classical
  have hm : ∃ a, σ a ≠ a := by
    by_contra! h
    apply hσ
    ext a
    exact h a
  obtain ⟨a,ha⟩ := hm
  let b := σ a
  have hab : a ≠ b := fun e => ha e.symm
  have hb : σ b ≠ b := by
    intro h
    apply hab
    apply σ.injective
    simpa [b] using h.symm
  let A := colourClass w a
  let B := colourClass w b
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have ex : w x = a := (mem_filter.mp hx).2
    have ey : w x = b := (mem_filter.mp hy).2
    exact hab (ex.symm.trans ey)
  have sub : A ∪ B ⊆ univ.filter (fun x => w x ≠ (σ ∘ w) x) := by
    intro x hx
    simp only [mem_union] at hx
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    rcases hx with hx | hx
    · have e : w x = a := (mem_filter.mp hx).2
      simpa [e, ne_comm] using ha
    · have e : w x = b := (mem_filter.mp hx).2
      simpa [e, ne_comm] using hb
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis] at hc
  change A.card + B.card ≤ hammingDist w (σ ∘ w) at hc
  have hA : s ≤ A.card := hsize a
  have hB : s ≤ B.card := hsize b
  omega

/-- A Hamming ball of radius less than the least class size contains at
most one representative of any orbit under colour permutations. -/
theorem unique_in_ball (w v : X → C) (s R : ℕ)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (hR : R < s)
    (σ : Equiv.Perm C)
    (hv : hammingDist w v ≤ R) (hσv : hammingDist w (σ ∘ v) ≤ R) :
    σ = Equiv.refl C := by
  classical
  by_contra hne
  have low := perm_distance_lower w s hsize σ hne
  have triangle := hammingDist_triangle w (σ ∘ v) (σ ∘ w)
  have hcomp : hammingDist (σ ∘ v) (σ ∘ w) = hammingDist v w :=
    hammingDist_comp (fun _ => σ) (fun _ => σ.injective)
  rw [hcomp, hammingDist_comm v w] at triangle
  omega

/-- Every renamed version is at least as far from the centre. -/
theorem nearest (w v : X → C) (s R : ℕ)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (hR : R < s)
    (hv : hammingDist w v ≤ R) (σ : Equiv.Perm C) :
    hammingDist w v ≤ hammingDist w (σ ∘ v) := by
  by_cases h : hammingDist w (σ ∘ v) ≤ R
  · have e := unique_in_ball w v s R hsize hR σ hv h
    subst σ
    simp
  · omega

/-- Colourings are identified when one is obtained by renaming colours. -/
def partitionSetoid : Setoid (X → C) where
  r v u := ∃ σ : Equiv.Perm C, σ ∘ v = u
  iseqv := ⟨
    fun v => ⟨Equiv.refl C, rfl⟩,
    fun {v u} ⟨σ, h⟩ => ⟨σ.symm, by
      subst u
      funext x
      exact σ.symm_apply_apply (v x)⟩,
    fun {v u z} ⟨σ, h⟩ ⟨τ, k⟩ => ⟨σ.trans τ, by
      subst u
      subst z
      rfl⟩⟩

def ballOrbit (w : X → C) (R : ℕ) (v : {v : X → C // hammingDist w v ≤ R}) :
    Quotient (partitionSetoid (X := X) (C := C)) :=
  Quotient.mk _ v.val

/-- The quotient map is injective on the ball. Its range is exactly the
partitions admitting a representative within the radius. -/
theorem ballOrbit_injective (w : X → C) (s R : ℕ)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (hR : R < s) :
    Function.Injective (ballOrbit w R) := by
  intro ⟨v,hv⟩ ⟨u,hu⟩ h
  apply Subtype.ext
  have rel := Quotient.exact h
  obtain ⟨σ,hσ⟩ := rel
  have eq : σ = Equiv.refl C := unique_in_ball w v s R hsize hR σ hv (by rw [hσ]; exact hu)
  subst σ
  simpa using hσ

/-- Counting labelled words in the ball counts the partitions in its image. -/
noncomputable def ballPartitionEquiv (w : X → C) (s R : ℕ)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (hR : R < s) :
    {v : X → C // hammingDist w v ≤ R} ≃ Set.range (ballOrbit w R) :=
  Equiv.ofInjective (ballOrbit w R) (ballOrbit_injective w s R hsize hR)

/-- The number of labelled words in the ball equals the number of represented
partitions. The finite colour hypothesis makes these finite counts. -/
theorem ball_count [Fintype C] (w : X → C) (s R : ℕ)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (hR : R < s) :
    Nat.card {v : X → C // hammingDist w v ≤ R} =
      Nat.card (Set.range (ballOrbit w R)) :=
  Nat.card_congr (ballPartitionEquiv w s R hsize hR)

/-- A word in this ball uses every colour. -/
theorem ball_surjective (w v : X → C) (s R : ℕ)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (hR : R < s)
    (hv : hammingDist w v ≤ R) : Function.Surjective v := by
  intro a
  obtain ⟨x, _, hx⟩ := retains_colour w v a (by have := hsize a; omega)
  exact ⟨x, hx⟩

/-- The orbit map for any additional property of words. For a property
preserved by renaming, the range is exactly the partitions having that
property and a representative in the ball. -/
def restrictedOrbit (w : X → C) (R : ℕ) (P : (X → C) → Prop)
    (v : {v : X → C // P v ∧ hammingDist w v ≤ R}) :
    Quotient (partitionSetoid (X := X) (C := C)) :=
  Quotient.mk _ v.val

theorem restrictedOrbit_injective (w : X → C) (s R : ℕ)
    (P : (X → C) → Prop)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (hR : R < s) :
    Function.Injective (restrictedOrbit w R P) := by
  intro ⟨v,hv⟩ ⟨u,hu⟩ h
  have e := ballOrbit_injective w s R hsize hR
    (show ballOrbit w R ⟨v,hv.2⟩ = ballOrbit w R ⟨u,hu.2⟩ from h)
  exact Subtype.ext (congrArg (fun z : {v : X → C // hammingDist w v ≤ R} => z.val) e)

noncomputable def restrictedPartitionEquiv (w : X → C) (s R : ℕ)
    (P : (X → C) → Prop)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (hR : R < s) :
    {v : X → C // P v ∧ hammingDist w v ≤ R} ≃ Set.range (restrictedOrbit w R P) :=
  Equiv.ofInjective (restrictedOrbit w R P) (restrictedOrbit_injective w s R P hsize hR)

theorem restricted_ball_count [Fintype C] (w : X → C) (s R : ℕ)
    (P : (X → C) → Prop)
    (hsize : ∀ a, s ≤ (colourClass w a).card) (hR : R < s) :
    Nat.card {v : X → C // P v ∧ hammingDist w v ≤ R} =
      Nat.card (Set.range (restrictedOrbit w R P)) :=
  Nat.card_congr (restrictedPartitionEquiv w s R P hsize hR)

end ClassicalSchur.LocalCounting
