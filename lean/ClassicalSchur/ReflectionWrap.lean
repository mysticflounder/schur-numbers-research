/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.MultiplierReflection
import Mathlib.Data.Finset.Sym

/-!
# Reflection mismatches and monochromatic modular wraps

In an ordinary Schur colouring, each summand of a monochromatic wrap has a
different colour from its reflection. Deleting the larger member of each
mismatched reflection pair leaves a partial modular Schur colouring.

See `docs/classical-schur-s6/width128-theorem-search-20261130.md` for the
arguments that led to these statements.
-/

namespace ClassicalSchur

/-- The two ordinary triples `(t - a) + z = b` and `(t - b) + z = a`
force both summands of a monochromatic wrap to differ from their reflections. -/
theorem wrap_reflection_mismatches {n t : ℕ} {c : ℕ → Fin n}
    (hc : SchurColoring (t - 1) c) {a b z : ℕ}
    (ha : a < t) (hb : b < t) (hz : 0 < z) (hwrap : a + b = t + z)
    (hab : c a = c b) (hza : c z = c a) :
    c a ≠ c (t - a) ∧ c b ≠ c (t - b) := by
  constructor
  · intro h
    have hsum : t - a + z = b := by omega
    have hsame : c (t - a) = c z := h.symm.trans hza.symm
    have hne := hc (t - a) z (by omega) hz (by omega) hsame
    exact hne (by rw [hsum, ← hab, ← h])
  · intro h
    have hsum : t - b + z = a := by omega
    have hsame : c (t - b) = c z := h.symm.trans (hab.symm.trans hza.symm)
    have hne := hc (t - b) z (by omega) hz (by omega) hsame
    exact hne (by rw [hsum, hab, h])

/-- Nonzero residues after deleting the larger member of each mismatched
reflection pair. -/
def reflectionRetained {n : ℕ} (t : ℕ) (c : ℕ → Fin n) : Finset ℕ :=
  (Finset.Ico 1 t).filter fun x => 2 * x ≤ t ∨ c x = c (t - x)

/-- Restricting an ordinary Schur colouring to `reflectionRetained` gives a
partial modular Schur colouring modulo `t`. -/
theorem reflectionRetained_modular_sum_free {n t : ℕ} {c : ℕ → Fin n}
    (hc : SchurColoring (t - 1) c) {a b z : ℕ}
    (ha : a ∈ reflectionRetained t c) (hb : b ∈ reflectionRetained t c)
    (hz : z ∈ reflectionRetained t c) (hsum : (a + b) % t = z)
    (hab : c a = c b) : c z ≠ c a := by
  simp only [reflectionRetained, Finset.mem_filter, Finset.mem_Ico] at ha hb hz
  intro hza
  by_cases hlow : a + b < t
  · rw [Nat.mod_eq_of_lt hlow] at hsum
    exact hc a b (by omega) (by omega) (by omega) hab (hsum ▸ hza)
  · rw [Nat.mod_eq_sub_mod (by omega : t ≤ a + b), Nat.mod_eq_of_lt (by omega)] at hsum
    have hm := wrap_reflection_mismatches hc ha.1.2 hb.1.2 (by omega) (by omega) hab hza
    have haLow := ha.2.resolve_right hm.1
    have hbLow := hb.2.resolve_right hm.2
    omega

/-- Smaller representatives of the mismatched reflected pairs on the nonzero residues. -/
def reflectionMismatches {n : ℕ} (t : ℕ) (c : ℕ → Fin n) : Finset ℕ :=
  (Finset.Icc 1 (t / 2)).filter fun x => c x ≠ c (t - x)

/-- Exactly one nonzero residue is deleted for each mismatched reflection pair. -/
theorem card_reflectionRetained_complement {n t : ℕ} (c : ℕ → Fin n) :
    ((Finset.Ico 1 t) \ reflectionRetained t c).card = (reflectionMismatches t c).card := by
  have hImage :
      (Finset.Ico 1 t) \ reflectionRetained t c =
        (reflectionMismatches t c).image (fun x => t - x) := by
    ext a
    simp only [Finset.mem_sdiff, reflectionRetained, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_image, reflectionMismatches, Finset.mem_Icc]
    constructor
    · rintro ⟨ha, hretained⟩
      have hlarge : ¬ 2 * a ≤ t := fun h => hretained ⟨ha, Or.inl h⟩
      have hmismatch : c a ≠ c (t - a) := fun h => hretained ⟨ha, Or.inr h⟩
      refine ⟨t - a, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rwa [show t - (t - a) = a by omega, ne_comm]
    · rintro ⟨x, ⟨hx, hmismatch⟩, rfl⟩
      have hxlt : x < t := by omega
      have hreflect : t - (t - x) = x := by omega
      have hstrict : 2 * x < t := by
        by_contra h
        exact hmismatch (by rw [show t - x = x by omega])
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rintro ⟨_, hlow | heq⟩
      · omega
      · rw [hreflect] at heq
        exact hmismatch heq.symm
  rw [hImage]
  apply Finset.card_image_of_injOn
  intro x hx y hy heq
  simp only [Finset.mem_coe, reflectionMismatches, Finset.mem_filter, Finset.mem_Icc] at hx hy
  change t - x = t - y at heq
  omega

/-- Monochromatic wraps, with the two summands in nondecreasing order. -/
def monochromaticWrapPairs {n : ℕ} (t : ℕ) (c : ℕ → Fin n) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 t).product (Finset.Ico 1 t)).filter fun p =>
    p.1 ≤ p.2 ∧ t < p.1 + p.2 ∧ c p.1 = c p.2 ∧ c (p.1 + p.2 - t) = c p.1

private theorem mem_monochromaticWrapPairs {n t : ℕ} {c : ℕ → Fin n} {p : ℕ × ℕ} :
    p ∈ monochromaticWrapPairs t c ↔
      (1 ≤ p.1 ∧ p.1 < t) ∧ (1 ≤ p.2 ∧ p.2 < t) ∧ p.1 ≤ p.2 ∧ t < p.1 + p.2 ∧
        c p.1 = c p.2 ∧ c (p.1 + p.2 - t) = c p.1 := by
  simp [monochromaticWrapPairs, and_assoc]

private theorem mem_reflectionMismatches_representative {n t a : ℕ} {c : ℕ → Fin n}
    (ha : 0 < a) (hat : a < t) (hm : c a ≠ c (t - a)) :
    reflectionRepresentative t a ∈ reflectionMismatches t c := by
  simp only [reflectionMismatches, Finset.mem_filter, Finset.mem_Icc, reflectionRepresentative]
  by_cases h : a ≤ t - a
  · rw [min_eq_left h]
    exact ⟨⟨ha, by omega⟩, hm⟩
  · rw [min_eq_right (by omega : t - a ≤ a)]
    exact ⟨⟨by omega, by omega⟩, by rwa [show t - (t - a) = a by omega, ne_comm]⟩

private theorem reflectionRepresentative_eq_iff {t a b : ℕ} (ha : a < t) (hb : b < t) :
    reflectionRepresentative t a = reflectionRepresentative t b ↔ a = b ∨ a = t - b := by
  unfold reflectionRepresentative
  constructor
  · intro heq
    rcases le_total a (t - a) with hda | hda <;>
      rcases le_total b (t - b) with hdb | hdb
    · rw [min_eq_left hda, min_eq_left hdb] at heq
      exact Or.inl heq
    · rw [min_eq_left hda, min_eq_right hdb] at heq
      exact Or.inr heq
    · rw [min_eq_right hda, min_eq_left hdb] at heq
      exact Or.inr (by omega)
    · rw [min_eq_right hda, min_eq_right hdb] at heq
      exact Or.inl (by omega)
  · rintro (rfl | heq)
    · rfl
    · rw [heq, show t - (t - b) = b by omega, min_comm]

/-- A wrap with distinct summands uses two different reflection pairs. -/
theorem wrap_distinct_reflectionRepresentatives {t a b : ℕ} (ha : a < t) (hb : b < t)
    (hwrap : t < a + b) (hne : a ≠ b) :
    reflectionRepresentative t a ≠ reflectionRepresentative t b := by
  intro heq
  rcases (reflectionRepresentative_eq_iff ha hb).mp heq with hab | hreflect
  · exact hne hab
  · omega

private def wrapReflectionPairs (t : ℕ) (p : ℕ × ℕ) : Sym2 ℕ :=
  s(t - p.2, reflectionRepresentative t p.1)

private theorem wrapReflectionPairs_le {t : ℕ} {p : ℕ × ℕ}
    (hle : p.1 ≤ p.2) (hwrap : t < p.1 + p.2) :
    t - p.2 ≤ reflectionRepresentative t p.1 :=
  le_min (by omega) (by omega)

private theorem wrapReflectionPairs_mapsTo {n t : ℕ} {c : ℕ → Fin n}
    (hc : SchurColoring (t - 1) c) :
    Set.MapsTo (wrapReflectionPairs t) (monochromaticWrapPairs t c : Set (ℕ × ℕ))
      ((reflectionMismatches t c).sym2 : Set (Sym2 ℕ)) := by
  intro p hp
  obtain ⟨ha, hb, hab, hwrap, hcolors, hz⟩ :=
    mem_monochromaticWrapPairs.mp (Finset.mem_coe.mp hp)
  have hm := wrap_reflection_mismatches hc ha.2 hb.2 (by omega) (by omega) hcolors hz
  apply Finset.mk_mem_sym2_iff.mpr
  refine ⟨?_, mem_reflectionMismatches_representative ha.1 ha.2 hm.1⟩
  have hbRep : reflectionRepresentative t p.2 = t - p.2 := min_eq_right (by omega)
  rw [← hbRep]
  exact mem_reflectionMismatches_representative hb.1 hb.2 hm.2

private theorem wrapReflectionPairs_injOn {n t : ℕ} {c : ℕ → Fin n}
    (hc : SchurColoring (t - 1) c) :
    Set.InjOn (wrapReflectionPairs t) (monochromaticWrapPairs t c : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  obtain ⟨ha, hb, hab, hwrap, hcolors, hz⟩ :=
    mem_monochromaticWrapPairs.mp (Finset.mem_coe.mp hp)
  obtain ⟨ha', hb', hab', hwrap', hcolors', _⟩ :=
    mem_monochromaticWrapPairs.mp (Finset.mem_coe.mp hq)
  -- The larger summand reflects to the smaller representative of the two.
  have hpOrder := wrapReflectionPairs_le hab hwrap
  have hqOrder := wrapReflectionPairs_le hab' hwrap'
  have ⟨hfirst, hsecond⟩ :
      t - p.2 = t - q.2 ∧ reflectionRepresentative t p.1 = reflectionRepresentative t q.1 := by
    rcases Sym2.eq_iff.mp heq with h | ⟨hleft, hright⟩
    · exact h
    · exact ⟨by omega, by omega⟩
  have hbeq : p.2 = q.2 := by omega
  refine Prod.ext ?_ hbeq
  rcases (reflectionRepresentative_eq_iff ha.2 ha'.2).mp hsecond with he | he
  · exact he
  · have hme := (wrap_reflection_mismatches hc ha.2 hb.2 (by omega) (by omega) hcolors hz).1
    have hreflect : t - p.1 = q.1 := by omega
    apply (hme ?_).elim
    rw [hreflect, hcolors, hbeq, hcolors']

/-- An ordinary Schur colouring with `r` mismatched reflection pairs has at
most `r * (r + 1) / 2` monochromatic modular wraps, counting the two summands
without order and including doubles. -/
theorem card_monochromaticWrapPairs_le {n t : ℕ} {c : ℕ → Fin n}
    (hc : SchurColoring (t - 1) c) :
    let r := (reflectionMismatches t c).card
    (monochromaticWrapPairs t c).card ≤ r * (r + 1) / 2 := by
  dsimp
  have hcard := Finset.card_le_card_of_injOn (wrapReflectionPairs t)
    (wrapReflectionPairs_mapsTo hc) (wrapReflectionPairs_injOn hc)
  rw [Finset.card_sym2, Nat.choose_two_right] at hcard
  simpa [Nat.mul_comm] using hcard

/-- If a positive modulus is divisible by three, the diagonal corresponding to
the reflected pair of `t / 3` is unavailable to any monochromatic wrap. -/
theorem card_monochromaticWrapPairs_le_of_three_dvd {n t : ℕ} {c : ℕ → Fin n}
    (hc : SchurColoring (t - 1) c) (ht : 0 < t) (ht3 : 3 ∣ t) :
    let r := (reflectionMismatches t c).card
    (monochromaticWrapPairs t c).card ≤ r * (r + 1) / 2 - 1 := by
  obtain ⟨k, hk⟩ := ht3
  have hcolor : c (k + k) ≠ c k := hc k k (by omega) (by omega) (by omega) rfl
  have hmismatch : c k ≠ c (t - k) := by
    rw [show t - k = k + k by omega]
    exact hcolor.symm
  have hkRep : reflectionRepresentative t k = k := min_eq_left (by omega)
  have hkMem : k ∈ reflectionMismatches t c := by
    rw [← hkRep]
    exact mem_reflectionMismatches_representative (by omega) (by omega) hmismatch
  have hdiag : s(k, k) ∈ (reflectionMismatches t c).sym2 :=
    Finset.mk_mem_sym2_iff.mpr ⟨hkMem, hkMem⟩
  have hmaps : Set.MapsTo (wrapReflectionPairs t) (monochromaticWrapPairs t c : Set (ℕ × ℕ))
      (((reflectionMismatches t c).sym2.erase s(k, k)) : Set (Sym2 ℕ)) := by
    intro p hp
    apply Finset.mem_erase.mpr
    refine ⟨?_, wrapReflectionPairs_mapsTo hc hp⟩
    intro heq
    obtain ⟨ha, hb, _, hwrap, _, hz⟩ :=
      mem_monochromaticWrapPairs.mp (Finset.mem_coe.mp hp)
    obtain ⟨hfst, hsnd⟩ :
        t - p.2 = k ∧ reflectionRepresentative t p.1 = k := by
      change s(t - p.2, reflectionRepresentative t p.1) = s(k, k) at heq
      exact (Sym2.eq_iff.mp heq).elim id id
    rw [← hkRep] at hsnd
    have hcases := (reflectionRepresentative_eq_iff ha.2 (by omega : k < t)).mp hsnd
    have haEq : p.1 = k + k := by omega
    have hzEq : p.1 + p.2 - t = k := by omega
    rw [hzEq, haEq] at hz
    exact hcolor hz.symm
  dsimp
  have hcard := Finset.card_le_card_of_injOn (wrapReflectionPairs t) hmaps
    (wrapReflectionPairs_injOn hc)
  rw [Finset.card_erase_of_mem hdiag, Finset.card_sym2, Nat.choose_two_right] at hcard
  simpa [Nat.mul_comm] using hcard

end ClassicalSchur
