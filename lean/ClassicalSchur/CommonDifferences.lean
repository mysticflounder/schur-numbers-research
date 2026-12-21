/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.MixedPairCore
import Mathlib

/-!
# Differences shared by all nonterminal colours

For a proper colouring, a positive difference present in each colour other
than a distinguished colour must itself have the distinguished colour.
The common differences consequently contain no Schur triple.
-/

namespace ClassicalSchur.CommonDifferences

open MixedPairCore

/-- A colour occurring at two sites a positive distance apart is excluded
at that distance. -/
theorem colour_ne_of_difference {k n : Nat} {c : Nat → Fin k}
    (hc : Proper n c) {a d : Nat} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (had : a + d ≤ n) (he : c a = c (a + d)) : c d ≠ c a := by
  intro h
  exact hc a d ha hd had ⟨h.symm, h.trans he⟩

/-- A positive interval element occurring as a difference in every colour
other than the distinguished colour. -/
def Common {k : Nat} (n : Nat) (c : Nat → Fin k) (terminal : Fin k) (d : Nat) : Prop :=
  1 ≤ d ∧ d ≤ n ∧ ∀ p, p ≠ terminal →
    ∃ a, 1 ≤ a ∧ a + d ≤ n ∧ c a = p ∧ c (a + d) = p

/-- Every such common difference lies in the distinguished colour. -/
theorem colour_eq_terminal {k n : Nat} {c : Nat → Fin k} {terminal : Fin k}
    (hc : Proper n c) {d : Nat} (hd : Common n c terminal d) :
    c d = terminal := by
  by_cases he : c d = terminal
  · exact he
  · obtain ⟨a, ha, had, hca, hcad⟩ := hd.2.2 (c d) he
    exact False.elim (colour_ne_of_difference hc ha hd.1 had (hca.trans hcad.symm) hca.symm)

/-- No three common differences form a Schur triple, including doubles. -/
theorem no_add {k n : Nat} {c : Nat → Fin k} {terminal : Fin k}
    (hc : Proper n c) {a b : Nat} (ha : Common n c terminal a)
    (hb : Common n c terminal b) (hs : Common n c terminal (a + b)) : False := by
  apply hc a b ha.1 hb.1 hs.2.1
  exact ⟨(colour_eq_terminal hc ha).trans (colour_eq_terminal hc hb).symm,
    (colour_eq_terminal hc hb).trans (colour_eq_terminal hc hs).symm⟩

/-- A colour has three equally spaced sites of positive step d. -/
def HasProgression {k : Nat} (n : Nat) (c : Nat → Fin k) (p : Fin k) (d : Nat) : Prop :=
  ∃ a, 1 ≤ a ∧ a + 2 * d ≤ n ∧ c a = p ∧ c (a + d) = p ∧ c (a + 2 * d) = p

/-- Three equally spaced sites exclude their colour at both d and 2d. -/
theorem progression_excludes_steps {k n : Nat} {c : Nat → Fin k} {p : Fin k} {d : Nat}
    (hc : Proper n c) (hd : 1 ≤ d) (hp : HasProgression n c p d) :
    c d ≠ p ∧ c (2 * d) ≠ p := by
  obtain ⟨a, ha, hu, h0, h1, h2⟩ := hp
  constructor
  · intro h
    exact colour_ne_of_difference hc ha hd (by omega : a + d ≤ n)
      (h0.trans h1.symm) (h.trans h0.symm)
  · intro h
    exact colour_ne_of_difference hc ha (by omega : 1 ≤ 2 * d) hu
      (h0.trans h2.symm) (h.trans h0.symm)

/-- The nonterminal colours with a three-site progression of step d. -/
noncomputable def progressionColours {k : Nat} (n : Nat) (c : Nat → Fin k)
    (terminal : Fin k) (d : Nat) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun p => p ≠ terminal ∧ HasProgression n c p d)

/-- With both steps nonterminal, at most k−3 nonterminal colours contain
three equally spaced sites with that step. -/
theorem nonterminal_progressions_card_le {k n : Nat} {c : Nat → Fin k}
    {terminal : Fin k} {d : Nat} (hc : Proper n c) (hd : 1 ≤ d)
    (h2 : 2 * d ≤ n) (h1t : c d ≠ terminal) (h2t : c (2 * d) ≠ terminal) :
    (progressionColours n c terminal d).card ≤ k - 3 := by
  classical
  have h12 : c d ≠ c (2 * d) := by
    intro he
    exact hc d d hd hd (by omega) ⟨rfl, by simpa [two_mul] using he⟩
  let A : Finset (Fin k) := ((Finset.univ.erase terminal).erase (c d)).erase (c (2 * d))
  have hsub : progressionColours n c terminal d ⊆ A := by
    intro p hp
    simp only [progressionColours, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have he := progression_excludes_steps hc hd hp.2
    simp only [A, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨Ne.symm he.2, Ne.symm he.1, hp.1⟩
  have hcard : A.card = k - 3 := by
    simp [A, h1t, h2t, Ne.symm h12]
    omega
  exact hcard ▸ Finset.card_le_card hsub

/-- In six colours, the same hypotheses leave at most three nonterminal
colours with a three-site progression. -/
theorem six_colour_progressions_card_le_three {n : Nat} {c : Nat → Fin 6}
    {terminal : Fin 6} {d : Nat} (hc : Proper n c) (hd : 1 ≤ d)
    (h2 : 2 * d ≤ n) (h1t : c d ≠ terminal) (h2t : c (2 * d) ≠ terminal) :
    (progressionColours n c terminal d).card ≤ 3 := by
  simpa using nonterminal_progressions_card_le hc hd h2 h1t h2t

end ClassicalSchur.CommonDifferences
