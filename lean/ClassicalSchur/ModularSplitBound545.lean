/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Midpoint
import ClassicalSchur.TerminalSaturation546

/-!
# Counting monochromatic modular sums on the 545-site prefix

Each wrapped sum determines an unordered pair of split labels, with repetition.
The larger addend is determined by the smaller label. Its colour resolves the
choice of endpoint for the other label. The label 182 must split, and its
diagonal cannot occur.
-/

namespace ClassicalSchur.ModularSplitBound545

open Finset MixedPairCore TerminalSaturation546

theorem proper_of_schurColoring {c : Word} (hc : SchurColoring 545 c) :
    Proper 545 c := by
  rintro x y hx hy hxy ⟨he, hz⟩
  exact hc x y hx hy hxy he (he.trans hz).symm

/-- Representatives of complementary pairs with different colours. -/
def splitLabels (c : Word) : Finset ℕ :=
  (ObstructionClosure546.mixedLabels c).toFinset

@[simp] theorem mem_splitLabels {c : Word} {i : ℕ} :
    i ∈ splitLabels c ↔ 1 ≤ i ∧ i ≤ 272 ∧ c i ≠ c (546 - i) := by
  rw [splitLabels, List.mem_toFinset, ObstructionClosure546.mem_mixedLabels]

theorem card_splitLabels (c : Word) :
    (splitLabels c).card = (ObstructionClosure546.mixedLabels c).length := by
  have nd : (ObstructionClosure546.mixedLabels c).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)
  exact List.toFinset_card_of_nodup nd

/-- Each unordered pair is listed once, including a double when it wraps.
Properness rules out all monochromatic sums below 546. -/
def modularPairs (c : Word) : Finset (ℕ × ℕ) :=
  (Icc 1 545 ×ˢ Icc 1 545).filter fun (x, y) =>
    x ≤ y ∧ 546 < x + y ∧ c x = c y ∧ c y = c (x + y - 546)

@[simp] theorem mem_modularPairs {c : Word} {x y : ℕ} :
    (x, y) ∈ modularPairs c ↔
      1 ≤ x ∧ x ≤ 545 ∧ 1 ≤ y ∧ y ≤ 545 ∧ x ≤ y ∧ 546 < x + y ∧
        c x = c y ∧ c y = c (x + y - 546) := by
  simp only [modularPairs, mem_filter, mem_product, mem_Icc, and_assoc]

-- Keep unification from expanding the full product of the two intervals.
attribute [local irreducible] modularPairs splitLabels

/-- The right side unfolds the modular-pair predicate used by the locked model.
This statement requires no pattern or catalogue hypothesis. -/
theorem modularPairs_spec {c : Word} {x y : ℕ} :
    (x, y) ∈ modularPairs c ↔ 0 < x ∧ x ≤ y ∧ y ≤ 545 ∧ 546 < x + y ∧
      c x = c y ∧ c x = c (x + y - 546) := by
  rw [mem_modularPairs]
  constructor
  · rintro ⟨hx, _, _, hy, hle, hw, he, hz⟩
    exact ⟨hx, hle, hy, hw, he, he.trans hz⟩
  · rintro ⟨hx, hle, hy, hw, he, hz⟩
    exact ⟨hx, hle.trans hy, le_trans hx hle, hy, hle, hw, he, he.symm.trans hz⟩

theorem split_182 {c : Word} (hp : Proper 545 c) : 182 ∈ splitLabels c := by
  refine mem_splitLabels.mpr ⟨by decide, by decide, ?_⟩
  exact fun h => hp 182 182 (by decide) (by decide) (by decide) ⟨rfl, h⟩

/-- If the reflected first addend had the same colour, it would add to the
wrapped residue to give the second addend in the ordinary interval. -/
private theorem addend_split {c : Word} (hp : Proper 545 c) {x y : ℕ}
    (hx : x ≤ 545) (hy : y ≤ 545) (hw : 546 < x + y)
    (hxy : c x = c y) (hz : c y = c (x + y - 546)) :
    c x ≠ c (546 - x) := by
  intro h
  apply hp (546 - x) (x + y - 546) (by omega) (by omega) (by omega)
  rw [show 546 - x + (x + y - 546) = y by omega]
  exact ⟨h.symm.trans (hxy.trans hz), hz.symm⟩

private theorem label_mem {c : Word} {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 545)
    (hs : c x ≠ c (546 - x)) : rep 546 x ∈ splitLabels c := by
  have hmid : x ≠ 273 := by rintro rfl; exact hs rfl
  apply mem_splitLabels.mpr
  unfold rep
  refine ⟨by omega, by omega, ?_⟩
  rcases le_total x (546 - x) with h | h
  · rwa [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, show 546 - (546 - x) = x by omega]
    exact Ne.symm hs

private def labels (p : ℕ × ℕ) : Sym2 ℕ := s(rep 546 p.1, rep 546 p.2)

private theorem labels_mem {c : Word} (hp : Proper 545 c) {p : ℕ × ℕ}
    (h : p ∈ modularPairs c) :
    labels p ∈ (splitLabels c).sym2.erase s(182, 182) := by
  obtain ⟨x,y⟩ := p
  obtain ⟨hx, hx', hy, hy', hle, hw, hxy, hz⟩ :=
    (mem_modularPairs (c := c) (x := x) (y := y)).mp h
  have hxs := addend_split hp hx' hy' hw hxy hz
  have hys := addend_split hp hy' hx' (by omega) hxy.symm
    (by rw [add_comm y x]; exact hxy.trans hz)
  refine mem_erase.mpr ⟨?_, mk_mem_sym2_iff.mpr
    ⟨label_mem hx hx' hxs, label_mem hy hy' hys⟩⟩
  intro he
  change s(rep 546 x, rep 546 y) = s(182, 182) at he
  have hrep := Sym2.eq_iff.mp he
  unfold rep at hrep
  have ex : x = 364 := by omega
  have ey : y = 364 := by omega
  subst x y
  exact (mem_splitLabels.mp (split_182 hp)).2.2 hz.symm

private theorem labels_inj {c : Word} (hp : Proper 545 c) :
    Set.InjOn labels (modularPairs c : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv he
  obtain ⟨_, hx, _, hy, h₁, hw, hc, hz⟩ :=
    (mem_modularPairs (c := c) (x := x) (y := y)).mp hxy
  obtain ⟨_, hu, _, hv, h₂, hw', hc', _⟩ :=
    (mem_modularPairs (c := c) (x := u) (y := v)).mp huv
  change s(rep 546 x, rep 546 y) = s(rep 546 u, rep 546 v) at he
  have hrep := Sym2.eq_iff.mp he
  unfold rep at hrep
  -- Since x ≤ y and 546 < x + y, the smaller label is 546 − y.
  have ey : y = v := by omega
  subst v
  have ex : x = u := by
    by_contra h
    have hu' : u = 546 - x := by omega
    exact addend_split hp hx hy hw hc hz (hc.trans (hc'.symm.trans (congrArg c hu')))
  rw [ex]

/-- With s split pairs there are at most s(s+1)/2 − 1 modular sums. -/
theorem quadratic_bound {c : Word} (hp : Proper 545 c) :
    (modularPairs c).card ≤ (splitLabels c).card * ((splitLabels c).card + 1) / 2 - 1 := by
  have hdiag : s(182, 182) ∈ (splitLabels c).sym2 :=
    mk_mem_sym2_iff.mpr ⟨split_182 hp, split_182 hp⟩
  calc
    _ ≤ ((splitLabels c).sym2.erase s(182, 182)).card :=
      card_le_card_of_injOn (s := modularPairs c) labels
        (fun p h => labels_mem hp (p := p) h) (labels_inj hp)
    _ = _ := by
      rw [card_erase_of_mem hdiag, card_sym2, Nat.choose_two_right,
        Nat.add_sub_cancel, Nat.mul_comm]

/-- The linear bound holds through three split pairs. -/
theorem linear_bound_of_le_three {c : Word} (hp : Proper 545 c)
    (hs : (splitLabels c).card ≤ 3) :
    (modularPairs c).card ≤ 2 * (splitLabels c).card - 1 := by
  apply (quadratic_bound hp).trans
  generalize (splitLabels c).card = s at *
  interval_cases s <;> decide

/-- The compulsory split at 182 also excludes the zero case in natural subtraction. -/
theorem four_le_of_violation {c : Word} (hp : Proper 545 c)
    (hv : 2 * (splitLabels c).card ≤ (modularPairs c).card) :
    4 ≤ (splitLabels c).card := by
  have hpos := card_pos.mpr ⟨182, split_182 hp⟩
  by_contra h
  have hb := linear_bound_of_le_three hp (by omega)
  omega

end ClassicalSchur.ModularSplitBound545
