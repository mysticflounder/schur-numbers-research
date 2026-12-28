/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Mathlib

/-! Weighted counts for independent components and branches. The finite sets
may be finite sets of actual partial colour assignments. Costs are arbitrary
natural numbers, allowing Hamming costs as a special case. -/

namespace ClassicalSchur.LocalCounting

open scoped BigOperators

/-- Each allowed choice contributes one monomial at its cost. -/
noncomputable def polynomial {α : Type*} (s : Finset α) (cost : α → ℕ) : Polynomial ℕ :=
  ∑ a ∈ s, Polynomial.X ^ cost a

/-- Independent choices combine, and their costs add. -/
theorem polynomial_product {α β : Type*} (s : Finset α) (t : Finset β)
    (cost₁ : α → ℕ) (cost₂ : β → ℕ) :
    polynomial (s ×ˢ t) (fun p => cost₁ p.1 + cost₂ p.2) =
      polynomial s cost₁ * polynomial t cost₂ := by
  unfold polynomial
  rw [Finset.sum_product, Finset.sum_mul_sum]
  congr 1
  funext a
  congr 1
  funext b
  exact pow_add _ _ _

/-- A constraint on a pair that holds exactly when both component
constraints hold produces the product of the component polynomials. -/
theorem independent_components {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → Prop) (q : β → Prop) (valid : α × β → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred valid]
    (h : ∀ a ∈ s, ∀ b ∈ t, valid (a,b) ↔ p a ∧ q b)
    (cost₁ : α → ℕ) (cost₂ : β → ℕ) :
    polynomial ((s ×ˢ t).filter valid) (fun r => cost₁ r.1 + cost₂ r.2) =
      polynomial (s.filter p) cost₁ * polynomial (t.filter q) cost₂ := by
  rw [← polynomial_product]
  congr 1
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨ha,hb⟩, hv⟩
    obtain ⟨hp,hq⟩ := (h a ha b hb).mp hv
    exact ⟨⟨ha,hp⟩,⟨hb,hq⟩⟩
  · rintro ⟨⟨ha,hp⟩,⟨hb,hq⟩⟩
    exact ⟨⟨ha,hb⟩,(h a ha b hb).mpr ⟨hp,hq⟩⟩

/-- Partition the allowed assignments by the colour at a chosen site.
Every assignment belongs to exactly one branch. -/
theorem polynomial_branches {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset α) (colour : α → κ) (cost : α → ℕ) :
    polynomial s cost = ∑ c : κ, polynomial (s.filter fun a => colour a = c) cost := by
  unfold polynomial
  exact (Finset.sum_fiberwise s colour (fun a => Polynomial.X ^ cost a)).symm

/-- Hamming distance on a finite set of sites. -/
def hamming {ι C : Type*} [DecidableEq C] (s : Finset ι) (w v : ι → C) : ℕ :=
  (s.filter fun i => w i ≠ v i).card

/-- Disjoint site sets have additive Hamming costs. -/
theorem hamming_union {ι C : Type*} [DecidableEq ι] [DecidableEq C]
    (s t : Finset ι) (w v : ι → C) (hst : Disjoint s t) :
    hamming (s ∪ t) w v = hamming s w v + hamming t w v := by
  unfold hamming
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hst

/-- Factor an actual finite collection of global assignments by restricting
it to two components. The hypotheses state that restriction is one-to-one,
every pair of allowed local assignments is realized, and costs add. -/
theorem polynomial_of_split {γ α β : Type*} (whole : Finset γ)
    (s : Finset α) (t : Finset β) (split : γ → α × β)
    (cost : γ → ℕ) (cost₁ : α → ℕ) (cost₂ : β → ℕ)
    (hmem : ∀ g ∈ whole, split g ∈ s ×ˢ t)
    (hinj : ∀ g ∈ whole, ∀ h ∈ whole, split g = split h → g = h)
    (hsurj : ∀ p ∈ s ×ˢ t, ∃ g ∈ whole, split g = p)
    (hcost : ∀ g ∈ whole, cost g = cost₁ (split g).1 + cost₂ (split g).2) :
    polynomial whole cost = polynomial s cost₁ * polynomial t cost₂ := by
  rw [← polynomial_product]
  unfold polynomial
  apply Finset.sum_bij (fun g _ => split g)
  · exact hmem
  · exact hinj
  · intro p hp
    obtain ⟨g,hg,heq⟩ := hsurj p hp
    exact ⟨g,hg,heq⟩
  · intro g hg
    rw [hcost g hg]

/-- For a site set represented as a disjoint sum, when validity is the
conjunction of two local constraints, the global count is the product of
their local counts. The cost of a colouring is the sum of its local costs. -/
theorem colourings_disjoint_components {X Y C : Type*}
    [Fintype X] [Fintype Y] [Fintype C] [DecidableEq X] [DecidableEq Y] [DecidableEq C]
    (p : (X → C) → Prop) (q : (Y → C) → Prop)
    [DecidablePred p] [DecidablePred q]
    (costX : (X → C) → ℕ) (costY : (Y → C) → ℕ) :
    polynomial
      (Finset.univ.filter fun f : X ⊕ Y → C =>
        p (fun x => f (.inl x)) ∧ q (fun y => f (.inr y)))
      (fun f => costX (fun x => f (.inl x)) + costY (fun y => f (.inr y))) =
    polynomial (Finset.univ.filter p) costX * polynomial (Finset.univ.filter q) costY := by
  classical
  apply polynomial_of_split _ _ _
    (fun f => (fun x => f (.inl x), fun y => f (.inr y)))
  · intro f hf
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] using hf
  · intro f hf g hg h
    funext z
    cases z with
    | inl x => exact congrFun (congrArg Prod.fst h) x
    | inr y => exact congrFun (congrArg Prod.snd h) y
  · intro ⟨a,b⟩ hp
    refine ⟨Sum.elim a b, ?_, rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Sum.elim_inl, Sum.elim_inr] using hp
  · intro f hf
    rfl

end ClassicalSchur.LocalCounting
