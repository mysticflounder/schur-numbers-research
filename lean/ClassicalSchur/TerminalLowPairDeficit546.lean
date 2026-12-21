/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalHighLow546

/-! Count low-low pairs that cannot supply a high blocker. -/

namespace ClassicalSchur.TerminalLowPairDeficit546

open Finset TerminalHighLow546 TerminalOneHigh546

/-- Unordered low pairs outside the all-small pairs whose sum is too low. -/
noncomputable def badPairs (C L : Finset ℕ) : Finset (Sym2 ℕ) :=
  (C.sym2 \ L.sym2).filter (fun p => ssum p ≤ 273)

/-- Existing low-sum blockers restricted to the high target interval. -/
noncomputable def usefulLowSums (C L : Finset ℕ) : Finset ℕ :=
  (lowSums C L).filter (274 ≤ ·)

/-- Every high sum of two low sites is retained in the refined cover. -/
theorem useful_low_sum_mem (C L : Finset ℕ) {a b : ℕ} (ha : a ∈ C) (hb : b ∈ C)
    (hsmall : ∀ x ∈ L, x ≤ 135) (hab : 274 ≤ a + b) :
    a + b ∈ usefulLowSums C L := by
  exact mem_filter.mpr ⟨low_sum_mem C L ha hb hsmall hab, hab⟩

/-- The deficit counts exactly the low-sum pairs beyond the all-small pairs. -/
theorem badPairs_card (C L : Finset ℕ) (hLC : L ⊆ C)
    (hsmall : ∀ x ∈ L, x ≤ 135) :
    (badPairs C L).card + Nat.choose (L.card + 1) 2 =
      (C.sym2.filter (fun p => ssum p ≤ 273)).card := by
  classical
  have hsub : L.sym2 ⊆ C.sym2.filter (fun p => ssum p ≤ 273) := by
    intro p hp
    have hpC := sym2_mono hLC hp
    apply mem_filter.mpr
    refine ⟨hpC, ?_⟩
    induction p using Sym2.ind with
    | _ a b =>
      have hab := mk_mem_sym2_iff.mp hp
      have ha := hsmall a hab.1
      have hb := hsmall b hab.2
      simp [ssum]
      omega
  have heq : badPairs C L =
      (C.sym2.filter (fun p => ssum p ≤ 273)) \ L.sym2 := by
    ext p
    simp [badPairs, and_comm, and_left_comm]
  rw [heq]
  have hc := card_sdiff_add_card_eq_card hsub
  simpa [card_sym2] using hc

/-- Every low pair with too small a sum consumes one unit of the old
    low-pair capacity and cannot contribute a high blocker. -/
theorem usefulLowSums_card (C L : Finset ℕ) (hLC : L ⊆ C) :
    (usefulLowSums C L).card + (badPairs C L).card +
      Nat.choose (L.card + 1) 2 ≤ Nat.choose (C.card + 1) 2 := by
  classical
  let P := C.sym2 \ L.sym2
  let G := P.filter (fun p => ¬ ssum p ≤ 273)
  have hi : usefulLowSums C L ⊆ G.image ssum := by
    intro x hx
    obtain ⟨hx, hhigh⟩ := mem_filter.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, by omega⟩, rfl⟩
  have him : (usefulLowSums C L).card ≤ G.card :=
    (card_le_card hi).trans card_image_le
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p => ssum p ≤ 273)
  have hdiff := card_sdiff_of_subset (sym2_mono hLC)
  have hmono := card_le_card (sym2_mono hLC)
  rw [card_sym2, card_sym2] at hdiff
  rw [card_sym2, card_sym2] at hmono
  change (badPairs C L).card + G.card = P.card at hsplit
  change P.card = _ at hdiff
  omega

end ClassicalSchur.TerminalLowPairDeficit546
