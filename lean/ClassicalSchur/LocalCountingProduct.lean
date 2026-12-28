/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Mathlib

/-! The distance generating polynomial for independent lists of allowed colours. -/

namespace ClassicalSchur.LocalCountingProduct

open scoped BigOperators
open Finset Polynomial

variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]

/-- The sites at which a word differs from the reference word. -/
def changes (w v : I → C) : ℕ := (univ.filter fun i => v i ≠ w i).card

/-- A sum over actual allowed words, with exponent equal to Hamming distance. -/
noncomputable def generatingPolynomial (L : I → Finset C) (w : I → C) : Polynomial ℕ :=
  ∑ v ∈ Fintype.piFinset L, X ^ changes w v

omit [DecidableEq I] in
private theorem word_weight (w v : I → C) :
    (∏ i, if v i = w i then (1 : Polynomial ℕ) else X) = X ^ changes w v := by
  classical
  unfold changes
  rw [← Finset.prod_const X]
  symm
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : v i = w i <;> simp [h]

private theorem site_factor (L : Finset C) (c : C) (hc : c ∈ L) :
    (∑ d ∈ L, if d = c then (1 : Polynomial ℕ) else X) =
      1 + (L.card - 1 : ℕ) • X := by
  classical
  have eq := Finset.sum_erase_add L (fun d => if d = c then (1 : Polynomial ℕ) else X) hc
  have hs : (∑ d ∈ L.erase c, if d = c then (1 : Polynomial ℕ) else X) =
      (L.card - 1 : ℕ) • X := by
    calc
      _ = ∑ _d ∈ L.erase c, (X : Polynomial ℕ) := by
        apply Finset.sum_congr rfl
        intro d hd
        simp [(Finset.mem_erase.mp hd).1]
      _ = _ := by
        simp [Finset.card_erase_of_mem hc]
  simpa [hs, add_comm] using eq.symm

/-- Independent lists have one constant choice and one X for each alternative. -/
theorem generatingPolynomial_product (L : I → Finset C) (w : I → C)
    (h : ∀ i, w i ∈ L i) :
    generatingPolynomial L w = ∏ i, (1 + (L i).card.sub 1 • (X : Polynomial ℕ)) := by
  classical
  unfold generatingPolynomial
  simp_rw [← word_weight w]
  rw [← Finset.prod_univ_sum L (fun i d => if d = w i then (1 : Polynomial ℕ) else X)]
  apply Finset.prod_congr rfl
  intro i hi
  exact site_factor (L i) (w i) (h i)

/-- Each coefficient counts the allowed words at precisely that distance. -/
theorem coeff_generatingPolynomial (L : I → Finset C) (w : I → C) (d : ℕ) :
    (generatingPolynomial L w).coeff d =
      ((Fintype.piFinset L).filter fun v => changes w v = d).card := by
  classical
  simp [generatingPolynomial, Polynomial.coeff_X_pow,
    eq_comm]
end ClassicalSchur.LocalCountingProduct
