/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Single-hole residue bound

The bound from `coloring-model/future-blockers.md`, § A sharp bound,
in a finite abelian group. `A` is the legal colour class and `B` its
safe blocker offsets, so `B ⊆ A`, `A` is disjoint from `-A`, and no
sum of two members of `A` lies in `B`.
-/

namespace ClassicalSchur

open Finset
open scoped Pointwise

/-- The modular residue bound in any finite abelian group. -/
theorem singleHole_card_bound {G : Type*} [AddCommGroup G] [Fintype G]
    (A B : Finset G)
    (hBA : B ⊆ A)
    (hlegal : ∀ a ∈ A, -a ∉ A)
    (hsafe : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ B) :
    2 * A.card + B.card ≤ Fintype.card G ∧
      3 * B.card ≤ Fintype.card G := by
  classical
  let negA := A.image (fun a => -a)
  have hneg_card : negA.card = A.card := by
    dsimp [negA]
    exact Finset.card_image_of_injective _ neg_injective
  have hAneg : Disjoint A negA := by
    rw [Finset.disjoint_left]
    intro x hx hxneg
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hxneg
    exact hlegal a ha (heq ▸ hx)
  have hAB : B.card ≤ A.card := Finset.card_le_card hBA
  have bound : 2 * A.card + B.card ≤ Fintype.card G := by
    by_cases hB : B.Nonempty
    · obtain ⟨b, hb⟩ := hB
      let D := B.image (fun x => x - b)
      have hDcard : D.card = B.card := by
        dsimp [D]
        exact Finset.card_image_of_injective _ (fun _ _ h => by simpa using congrArg (fun z => z + b) h)
      have hAD : Disjoint A D := by
        rw [Finset.disjoint_left]
        intro a ha had
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp had
        have hab : a + b = x := by rw [← heq]; exact sub_add_cancel x b
        have hh := hsafe a ha b (hBA hb)
        exact hh (hab ▸ hx)
      have hnegD : Disjoint negA D := by
        rw [Finset.disjoint_left]
        intro a ha had
        obtain ⟨u, hu, hequ⟩ := Finset.mem_image.mp ha
        obtain ⟨x, hx, heqx⟩ := Finset.mem_image.mp had
        have hxb : x + u = b := by
          have heq : -u = x - b := hequ.trans heqx.symm
          apply eq_of_sub_eq_zero
          calc
            x + u - b = (x - b) + u := by abel
            _ = -u + u := by rw [← heq]
            _ = 0 := neg_add_cancel u
        have hh := hsafe x (hBA hx) u hu
        exact hh (hxb ▸ hb)
      have hdisj : Disjoint (A ∪ negA) D := Finset.disjoint_union_left.mpr ⟨hAD,hnegD⟩
      have hcard : ((A ∪ negA) ∪ D).card ≤ Fintype.card G := by
        calc
          ((A ∪ negA) ∪ D).card ≤ (Finset.univ : Finset G).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card G := Finset.card_univ
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hAneg,
        hneg_card, hDcard] at hcard
      omega
    · have hempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hcard : (A ∪ negA).card ≤ Fintype.card G := by
        calc
          (A ∪ negA).card ≤ (Finset.univ : Finset G).card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card G := Finset.card_univ
      rw [Finset.card_union_of_disjoint hAneg, hneg_card, hempty, Finset.card_empty] at *
      omega
  exact ⟨bound, by omega⟩

/-- In the cyclic group modulo `n`, the safe offsets occupy at most `n/3` sites. -/
theorem singleHole_zmod_card_bound {n : ℕ} [NeZero n] (A B : Finset (ZMod n))
    (hBA : B ⊆ A)
    (hlegal : ∀ a ∈ A, -a ∉ A)
    (hsafe : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ B) :
    2 * A.card + B.card ≤ n ∧ B.card ≤ n / 3 := by
  have h := singleHole_card_bound A B hBA hlegal hsafe
  simp only [ZMod.card] at h
  constructor
  · exact h.1
  · omega

/-- Blocker offsets within `T`, using the modular characterization. -/
noncomputable def singleHoleResidueOffsets {G : Type*} [AddCommGroup G]
    (A T : Finset G) : Finset G := by
  classical
  exact (A ∩ T).filter (fun z => ∀ x ∈ A, ∀ y ∈ A, x + y ≠ z)

/-- For any horizon `T`, the modular blocker set satisfies the sharp bound. -/
theorem singleHole_residueOffsets_card_bound {n : ℕ} [NeZero n]
    (A T : Finset (ZMod n)) (hlegal : ∀ a ∈ A, -a ∉ A) :
    let B := singleHoleResidueOffsets A T
    2 * A.card + B.card ≤ n ∧ B.card ≤ n / 3 := by
  classical
  let B := singleHoleResidueOffsets A T
  have hBA : B ⊆ A := by
    intro x hx
    simp only [B, singleHoleResidueOffsets, Finset.mem_filter, Finset.mem_inter] at hx
    exact hx.1.1
  have hsafe : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ B := by
    intro x hx y hy hxy
    simp only [B, singleHoleResidueOffsets, Finset.mem_filter, Finset.mem_inter] at hxy
    exact hxy.2 x hx y hy rfl
  exact singleHole_zmod_card_bound A B hBA hlegal hsafe

/-- An ordinary sum below `2*n` representing `z` modulo `n` is `z` or `n+z`. -/
theorem singleHole_modular_sum_cases {n x y z : ℕ} [NeZero n]
    (hx : x < n) (hy : y < n) (hz : z < n)
    (h : (x : ZMod n) + (y : ZMod n) = (z : ZMod n)) :
    x + y = z ∨ x + y = n + z := by
  have hm : (x + y) % n = z % n := by
    apply (ZMod.natCast_eq_natCast_iff' (x+y) z n).mp
    simpa using h
  rw [Nat.mod_eq_of_lt hz] at hm
  by_cases hlt : x + y < n
  · rw [Nat.mod_eq_of_lt hlt] at hm
    exact Or.inl hm
  · have hn : n ≤ x+y := by omega
    rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt (by omega : x + y - n < n)] at hm
    right
    omega

/-- Offsets from an ordinary prefix that are not blocked by an old pair. -/
noncomputable def singleHoleOffsets (n H : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact A.filter (fun z => z ≤ H ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ≠ n + z)

/-- The bound for the single-hole offsets as stated using ordinary integer sites. -/
theorem singleHole_offsets_card_bound {n H : ℕ} [NeZero n]
    (A : Finset ℕ)
    (hA : ∀ x ∈ A, 0 < x ∧ x < n)
    (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A)
    (hlegal : ∀ x ∈ A, ∀ y ∈ A, x + y ≠ n) :
    let B := singleHoleOffsets n H A
    2 * A.card + B.card ≤ n ∧ B.card ≤ n / 3 := by
  classical
  let B := singleHoleOffsets n H A
  let castA : Finset (ZMod n) := A.image (fun x : ℕ => (x : ZMod n))
  let castB : Finset (ZMod n) := B.image (fun x : ℕ => (x : ZMod n))
  have hBA : B ⊆ A := by
    intro x hx
    simp only [B, singleHoleOffsets, Finset.mem_filter] at hx
    exact hx.1
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod n)) ↑A := by
    intro x hx y hy hxy
    have h := congrArg ZMod.val hxy
    simpa [ZMod.val_natCast_of_lt (hA x hx).2, ZMod.val_natCast_of_lt (hA y hy).2] using h
  have hAcard : castA.card = A.card := Finset.card_image_of_injOn hinj
  have hBcard : castB.card = B.card := Finset.card_image_of_injOn (hinj.mono hBA)
  have hcastsub : castB ⊆ castA := Finset.image_subset_image hBA
  have hcastlegal : ∀ a ∈ castA, -a ∉ castA := by
    intro _ ha hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hb
    have heq' : (x : ZMod n) + (y : ZMod n) = 0 := by rw [heq]; simp
    have hz : 0 < n := NeZero.pos n
    have hc := singleHole_modular_sum_cases (hA x hx).2 (hA y hy).2 (z := 0) hz (by simpa using heq')
    rcases hc with hc | hc
    · have hxpos := (hA x hx).1; omega
    · exact hlegal x hx y hy (by omega)
  have hcastsafe : ∀ x ∈ castA, ∀ y ∈ castA, x + y ∉ castB := by
    intro _ hx _ hy hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hz
    have hzA := hBA hz
    have hc := singleHole_modular_sum_cases (hA a ha).2 (hA b hb).2 (hA z hzA).2 heq.symm
    rcases hc with hc | hc
    · exact (hsf a ha b hb) (hc ▸ hzA)
    · have hzsafe := (Finset.mem_filter.mp hz).2.2
      exact hzsafe a ha b hb hc
  have h := singleHole_zmod_card_bound castA castB hcastsub hcastlegal hcastsafe
  simpa [hAcard, hBcard] using h

/-- Equality forces all elements of the colour class to be safe offsets and
inside the horizon, and forces the modulus to be a multiple of three. -/
theorem singleHole_offsets_tight_necessary {n H : ℕ} [NeZero n]
    (A : Finset ℕ)
    (hA : ∀ x ∈ A, 0 < x ∧ x < n)
    (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A)
    (hlegal : ∀ x ∈ A, ∀ y ∈ A, x + y ≠ n)
    (htight : 3 * (singleHoleOffsets n H A).card = n) :
    3 ∣ n ∧ singleHoleOffsets n H A = A ∧ ∀ x ∈ A, x ≤ H := by
  classical
  let B := singleHoleOffsets n H A
  have hBA : B ⊆ A := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hbound := (singleHole_offsets_card_bound (H := H) A hA hsf hlegal).1
  have hcard : A.card = B.card := by
    have hle := Finset.card_le_card hBA
    change 2 * A.card + B.card ≤ n at hbound
    change 3 * B.card = n at htight
    omega
  have heq : B = A := Finset.eq_of_subset_of_card_le hBA (le_of_eq hcard)
  refine ⟨⟨B.card, ?_⟩, heq, ?_⟩
  · simpa [Nat.mul_comm] using htight.symm
  · intro x hx
    have hxB : x ∈ B := heq ▸ hx
    exact (Finset.mem_filter.mp hxB).2.1

/-- Equality in the packing bound forces the difference set to have minimum size. -/
theorem singleHole_tight_differenceSet {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G)
    (hBA : B ⊆ A)
    (hlegal : ∀ a ∈ A, -a ∉ A)
    (hsafe : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ B)
    (htight : 3 * B.card = Fintype.card G) :
    (B - B).card = B.card := by
  classical
  let negA := A.image (fun a => -a)
  let D := B - B
  have hneg_card : negA.card = A.card := by
    dsimp [negA]
    exact Finset.card_image_of_injective _ neg_injective
  have hAneg : Disjoint A negA := by
    rw [Finset.disjoint_left]
    intro x hx hxneg
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hxneg
    exact hlegal a ha (heq ▸ hx)
  have hAB : B.card ≤ A.card := Finset.card_le_card hBA
  have hbound := (singleHole_card_bound A B hBA hlegal hsafe).1
  have hcards : A.card = B.card := by omega
  have hAD : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro a ha had
    obtain ⟨x,hx,y,hy,heq⟩ := Finset.mem_sub.mp had
    have hay : a + y = x := by rw [← heq]; exact sub_add_cancel x y
    exact hsafe a ha y (hBA hy) (hay ▸ hx)
  have hnegD : Disjoint negA D := by
    rw [Finset.disjoint_left]
    intro a ha had
    obtain ⟨u, hu, hequ⟩ := Finset.mem_image.mp ha
    obtain ⟨x,hx,y,hy,heqx⟩ := Finset.mem_sub.mp had
    have hxu : x + u = y := by
      have heq : -u = x - y := hequ.trans heqx.symm
      apply eq_of_sub_eq_zero
      calc
        x + u - y = (x - y) + u := by abel
        _ = -u + u := by rw [← heq]
        _ = 0 := neg_add_cancel u
    exact hsafe x (hBA hx) u hu (hxu ▸ hy)
  have hdisj : Disjoint (A ∪ negA) D := Finset.disjoint_union_left.mpr ⟨hAD,hnegD⟩
  have hcard : ((A ∪ negA) ∪ D).card ≤ Fintype.card G := by
    calc
      ((A ∪ negA) ∪ D).card ≤ (Finset.univ : Finset G).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card G := Finset.card_univ
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hAneg,
    hneg_card, hcards] at hcard
  have hupper : D.card ≤ B.card := by omega
  by_cases hb : B.Nonempty
  · obtain ⟨b,hb⟩ := hb
    let shift := B.image (fun x => x-b)
    have hshift : shift ⊆ D := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_sub.mpr ⟨x,hx,b,hb,rfl⟩
    have hshiftcard : shift.card = B.card := by
      dsimp [shift]
      exact Finset.card_image_of_injective _ (fun _ _ h => by simpa using congrArg (fun z => z+b) h)
    have hlower := Finset.card_le_card hshift
    rw [hshiftcard] at hlower
    exact Nat.le_antisymm hupper hlower
  · have he : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
    simp [he]

/-- A finite set whose difference set has the same size is closed under
`x - y + z`. Hence it is a coset of its difference set. -/
theorem singleHole_minimal_difference_coset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (hmin : (B - B).card = B.card) :
    ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x - y + z ∈ B := by
  intro x hx y hy z hz
  have hsubset : B.image (fun t => t - z) ⊆ B - B := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_sub.mpr ⟨t, ht, z, hz, rfl⟩
  have hcard : (B.image (fun t => t-z)).card = (B-B).card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using congrArg (fun k => k+z) h), hmin]
  have heq : B.image (fun t => t-z) = B-B :=
    Finset.eq_of_subset_of_card_le hsubset hcard.ge
  have hxy : x-y ∈ B-B := Finset.mem_sub.mpr ⟨x,hx,y,hy,rfl⟩
  rw [← heq] at hxy
  obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hxy
  have : x-y+z=t := by rw [← hteq]; exact sub_add_cancel t z
  rwa [this]

/-- A nonempty finite set attaining the minimum difference-set size is a
translate of an additive subgroup. -/
theorem singleHole_minimal_difference_subgroup {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (hmin : (B - B).card = B.card) {b : G} (hb : b ∈ B) :
    ∃ H : AddSubgroup G, (∀ x, x ∈ B ↔ x - b ∈ H) ∧ Nat.card H = B.card := by
  classical
  have hclosed := singleHole_minimal_difference_coset B hmin
  let H : AddSubgroup G := {
    carrier := {x | x + b ∈ B}
    zero_mem' := by simpa using hb
    add_mem' := by
      intro x y hx hy
      change x + b ∈ B at hx
      change y + b ∈ B at hy
      change (x+y)+b ∈ B
      have hh := hclosed (x+b) hx b hb (y+b) hy
      convert hh using 1; abel
    neg_mem' := by
      intro x hx
      change x+b ∈ B at hx
      change -x+b ∈ B
      have hh := hclosed b hb (x+b) hx b hb
      convert hh using 1; abel
  }
  have hcoset : ∀ x, x ∈ B ↔ x - b ∈ H := by
    intro x
    change x ∈ B ↔ x-b+b ∈ B
    rw [sub_add_cancel]
  let e : {x // x ∈ B} ≃ H := {
    toFun := fun x => ⟨x.1 - b, (hcoset x.1).mp x.2⟩
    invFun := fun x => ⟨x.1 + b, (hcoset (x.1+b)).mpr (by simpa only [add_sub_cancel_right] using x.2)⟩
    left_inv := by intro x; apply Subtype.ext; simp
    right_inv := by intro x; apply Subtype.ext; simp
  }
  have hcard : Nat.card H = B.card := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact ⟨H, hcoset, hcard⟩

/-- Tight configurations are a nonzero residue class modulo three,
after passing to the modular residue group. -/
theorem singleHole_tight_nonzero_residue {n : ℕ} [NeZero n]
    (A B : Finset (ZMod n))
    (hBA : B ⊆ A)
    (hlegal : ∀ a ∈ A, -a ∉ A)
    (hsafe : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ B)
    (htight : 3 * B.card = n) :
    ∃ (hd : 3 ∣ n) (r : ZMod 3), r ≠ 0 ∧
      ∀ x, x ∈ B ↔ (ZMod.castHom hd (ZMod 3)) x = r := by
  classical
  have hBne : B.Nonempty := by
    by_contra h
    have he : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he] at htight
    exact NeZero.ne n htight.symm
  obtain ⟨b,hb⟩ := hBne
  have hsize : 3 * B.card = Fintype.card (ZMod n) := by simpa using htight
  have hmin := singleHole_tight_differenceSet A B hBA hlegal hsafe hsize
  obtain ⟨H,hcoset,hcard⟩ := singleHole_minimal_difference_subgroup B hmin hb
  have hd : 3 ∣ n := ⟨B.card, by omega⟩
  let f : ZMod n →+ ZMod 3 := (ZMod.castHom hd (ZMod 3)).toAddMonoidHom
  have hf : Function.Surjective f := ZMod.castHom_surjective hd
  have hk := AddSubgroup.card_ker_mul_card_of_surjective hf
  have hkcard : Nat.card f.ker = B.card := by
    change Nat.card f.ker * Nat.card (ZMod 3) = Nat.card (ZMod n) at hk
    simp only [Nat.card_zmod] at hk
    omega
  have hHker : H = f.ker := (IsAddCyclic.addSubgroup_eq_iff_card_eq).mpr (hcard.trans hkcard.symm)
  have hb_nonzero : f b ≠ 0 := by
    intro hbzero
    have hbker : b ∈ H := by rw [hHker]; exact hbzero
    have hneg : -b ∈ H := H.neg_mem hbker
    have hzero : 0 ∈ B := (hcoset 0).mpr (by simpa using hneg)
    have hh := hlegal 0 (hBA hzero)
    exact hh (by simpa using hBA hzero)
  refine ⟨hd, f b, hb_nonzero, ?_⟩
  intro x
  rw [hcoset, hHker]
  change f (x - b) = 0 ↔ f x = f b
  rw [map_sub, sub_eq_zero]

/-- Equality in the ordinary-site blocker bound forces precisely one nonzero
residue class modulo three below the hole, with the horizon covering the class. -/
theorem singleHole_offsets_tight_classification {n H : ℕ} [NeZero n]
    (A : Finset ℕ)
    (hA : ∀ x ∈ A, 0 < x ∧ x < n)
    (hsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A)
    (hlegal : ∀ x ∈ A, ∀ y ∈ A, x + y ≠ n)
    (htight : 3 * (singleHoleOffsets n H A).card = n) :
    ∃ (_hd : 3 ∣ n) (r : ZMod 3), r ≠ 0 ∧
      (∀ x, 0 < x → x < n → (x ∈ A ↔ (x : ZMod 3) = r)) ∧
      ∀ x ∈ A, x ≤ H := by
  classical
  let B := singleHoleOffsets n H A
  have hnecessary := singleHole_offsets_tight_necessary (H := H) A hA hsf hlegal htight
  have hBA : B = A := hnecessary.2.1
  let castA : Finset (ZMod n) := A.image (fun x : ℕ => (x : ZMod n))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod n)) ↑A := by
    intro x hx y hy hxy
    have h := congrArg ZMod.val hxy
    simpa [ZMod.val_natCast_of_lt (hA x hx).2, ZMod.val_natCast_of_lt (hA y hy).2] using h
  have hAcard : castA.card = A.card := Finset.card_image_of_injOn hinj
  have hcastlegal : ∀ a ∈ castA, -a ∉ castA := by
    intro _ ha hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hb
    have heq' : (x : ZMod n) + (y : ZMod n) = 0 := by rw [heq]; simp
    have hz : 0 < n := NeZero.pos n
    have hc := singleHole_modular_sum_cases (hA x hx).2 (hA y hy).2 (z := 0) hz (by simpa using heq')
    rcases hc with hc | hc
    · have hxpos := (hA x hx).1; omega
    · exact hlegal x hx y hy (by omega)
  have hcastsafe : ∀ x ∈ castA, ∀ y ∈ castA, x + y ∉ castA := by
    intro _ hx _ hy hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hz
    have hc := singleHole_modular_sum_cases (hA a ha).2 (hA b hb).2 (hA z hz).2 heq.symm
    rcases hc with hc | hc
    · exact (hsf a ha b hb) (hc ▸ hz)
    · have hzB : z ∈ B := hBA ▸ hz
      have hzsafe := (Finset.mem_filter.mp hzB).2.2
      exact hzsafe a ha b hb hc
  have hsize : 3 * castA.card = n := by rw [hAcard, ← hBA]; exact htight
  obtain ⟨hd, r, hr, hclass⟩ :=
    singleHole_tight_nonzero_residue castA castA (Finset.Subset.rfl) hcastlegal hcastsafe hsize
  refine ⟨hd,r,hr,?_,hnecessary.2.2⟩
  intro x hx0 hxn
  have hx : (x : ZMod n) ∈ castA ↔ x ∈ A := by
    constructor
    · intro hh
      obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hh
      have hv := congrArg ZMod.val heq
      have hxy : y = x := by
        simpa [ZMod.val_natCast_of_lt (hA y hy).2, ZMod.val_natCast_of_lt hxn] using hv
      simpa [hxy] using hy
    · intro hh
      exact Finset.mem_image.mpr ⟨x,hh,rfl⟩
  have hh := hclass (x : ZMod n)
  rw [hx] at hh
  simpa [ZMod.castHom_apply, ZMod.cast_natCast hd x] using hh

/-- Conversely, a full nonzero residue class modulo three attains equality
whenever the horizon includes the whole class. -/
theorem singleHole_offsets_tight_of_residue {n H : ℕ} [NeZero n]
    (A : Finset ℕ)
    (hA : ∀ x ∈ A, 0 < x ∧ x < n)
    (hd : 3 ∣ n) (r : ZMod 3) (hr : r ≠ 0)
    (hclass : ∀ x, 0 < x → x < n → (x ∈ A ↔ (x : ZMod 3) = r))
    (hH : ∀ x ∈ A, x ≤ H) :
    3 * (singleHoleOffsets n H A).card = n := by
  classical
  have hval : 0 < r.val ∧ r.val < 3 := by
    have hne : r.val ≠ 0 := by simpa [ZMod.val_eq_zero] using hr
    have hlt := ZMod.val_lt r
    omega
  have hmod : ∀ x : ℕ, (x : ZMod 3) = r ↔ x % 3 = r.val := by
    intro x
    constructor
    · intro h
      have hh := congrArg ZMod.val h
      simpa [ZMod.val_natCast] using hh
    · intro h
      apply ZMod.val_injective 3
      simpa [ZMod.val_natCast] using h
  have hB : singleHoleOffsets n H A = A := by
    apply Finset.filter_eq_self.mpr
    intro z hz
    refine ⟨hH z hz, ?_⟩
    intro x hx y hy hsum
    have hxr := (hclass x (hA x hx).1 (hA x hx).2).mp hx
    have hyr := (hclass y (hA y hy).1 (hA y hy).2).mp hy
    have hzr := (hclass z (hA z hz).1 (hA z hz).2).mp hz
    have heq := congrArg (fun t : ℕ => (t : ZMod 3)) hsum
    have hnzero : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr hd
    simp only [Nat.cast_add, hnzero, zero_add, hxr, hyr, hzr] at heq
    apply hr
    apply add_left_cancel (a := r)
    simpa using heq
  let q := n / 3
  have hn : 3*q = n := Nat.mul_div_cancel' hd
  have hset : A = (Finset.range q).image (fun k => 3*k + r.val) := by
    ext x
    constructor
    · intro hx
      have hxmod : x % 3 = r.val := (hmod x).mp ((hclass x (hA x hx).1 (hA x hx).2).mp hx)
      have hdiv := Nat.mod_add_div x 3
      have hq : x/3 < q := by have hlt := (hA x hx).2; omega
      apply Finset.mem_image.mpr
      refine ⟨x/3, Finset.mem_range.mpr hq, ?_⟩
      omega
    · intro hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      have hkq := Finset.mem_range.mp hk
      have hxpos : 0 < 3*k+r.val := by omega
      have hxlt : 3*k+r.val < n := by omega
      apply (hclass _ hxpos hxlt).mpr
      apply (hmod _).mpr
      have h := Nat.mod_add_div (3*k+r.val) 3
      omega
  have hcard : A.card = q := by
    rw [hset, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
  rw [hB,hcard]
  exact hn

end ClassicalSchur
