/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Signed

/-! The particular colours at 8 and 16 on the signed row. -/

namespace ClassicalSchur.Rule90

open Finset

/-- The colour of 8 cannot be adjacent to itself. The colour of 16
cannot recur two steps later. This rules out a run of five. -/
theorem signed_five {c : ℕ → Fin 5} (hc : Proper D c) (i : ℕ) (hu : i+4 < 103) :
    ∃ j, i ≤ j ∧ j ≤ i+4 ∧ c (signedSite j) ≠ c 8 ∧ c (signedSite j) ≠ c 16 := by
  have a (j : ℕ) (h : j+1 < 103) :
      c (signedSite j) = c 8 → c (signedSite (j+1)) ≠ c 8 :=
    signedSite_forbid hc (by omega) h (d := 1) (by decide) (by decide) (.inl rfl)
  have b (j : ℕ) (h : j+2 < 103) :
      c (signedSite j) = c 16 → c (signedSite (j+2)) ≠ c 16 :=
    signedSite_forbid hc (by omega) h (d := 2) (by decide) (by decide) (.inl rfl)
  by_contra! hn
  have either (j : ℕ) (hj : i ≤ j) (hk : j ≤ i+4) :
      c (signedSite j) = c 8 ∨ c (signedSite j) = c 16 :=
    or_iff_not_imp_left.mpr (hn j hj hk)
  have mid : c (signedSite (i+2)) ≠ c 8 := by
    intro h
    have l := (either (i+1) (by omega) (by omega)).resolve_left
      (fun e => a (i+1) (by omega) e h)
    have r := (either (i+3) (by omega) (by omega)).resolve_left (a (i+2) (by omega) h)
    exact b (i+1) (by omega) l r
  have h := (either (i+2) (by omega) (by omega)).resolve_left mid
  have l := (either i le_rfl (by omega)).resolve_right (fun e => b i (by omega) e h)
  have r := (either (i+4) (by omega) le_rfl).resolve_right (b (i+2) (by omega) h)
  have l' := (either (i+1) (by omega) (by omega)).resolve_left (a i (by omega) l)
  have r' := (either (i+3) (by omega) (by omega)).resolve_left
    (fun e => a (i+3) (by omega) e r)
  exact b (i+1) (by omega) l' r'

/-- At least one site in each of 20 disjoint blocks lies outside the pair. -/
theorem signedRow_pins_le {c : ℕ → Fin 5} (hc : Proper D c) :
    (signedRow.filter fun x => c x = c 8 ∨ c x = c 16).card ≤ 83 := by
  have get (k : Fin 20) := signed_five hc (5*k.val) (by omega)
  choose f h using get
  let T := signedRow.filter (fun x => ¬ (c x = c 8 ∨ c x = c 16))
  have hmem (k : Fin 20) : signedSite (f k) ∈ T := by
    obtain ⟨_,hi,hk⟩ := h k
    exact mem_filter.mpr ⟨mem_image.mpr ⟨f k,mem_range.mpr (by omega),rfl⟩,not_or.mpr hk⟩
  have hle : 20 ≤ T.card := by
    let g : Fin 20 → T := fun k => ⟨signedSite (f k), hmem k⟩
    have hi : Function.Injective g := by
      intro k l he
      obtain ⟨hk,uk,_⟩ := h k
      obtain ⟨hl,ul,_⟩ := h l
      have eq : f k = f l := signedSite_inj (by omega) (by omega) (congrArg Subtype.val he)
      omega
    simpa using Fintype.card_le_of_injective g hi
  have hsum := card_filter_add_card_filter_not (s := signedRow) (fun x => c x = c 8 ∨ c x = c 16)
  rw [signedRow_card] at hsum
  unfold T at hle
  omega

end ClassicalSchur.Rule90
