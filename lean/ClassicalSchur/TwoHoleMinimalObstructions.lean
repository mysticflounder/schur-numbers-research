/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TwoSidedBlockerProduct
import ClassicalSchur.TwoDemandWitnesses

/-!
# Minimal obstructions leaving one common color at two blanks

The arithmetic certificate for two blanks concerns the color of their gap.
This module identifies the minimal admissible assignments that leave just
that color legal at both blanks. The two-demand cover operates on witnesses
in the original fixed state. Properness is checked on the whole assignment.
-/

namespace ClassicalSchur.TwoSidedBlockers

open TwoDemandWitnesses
open scoped BigOperators Classical

variable {C : Type*}

/-- Every new assignment lies in the permitted window and avoids both targets. -/
abbrev ProperPairExtension (F : C → Set ℕ) (I : Set ℕ) (n u v : ℕ)
    (S : Assignments C n) : Prop :=
  ProperExtension F (I \ {v}) n u S

private theorem properPairExtension_right {F : C → Set ℕ} {I : Set ℕ} {n u v : ℕ}
    {S : Assignments C n} (hS : ProperPairExtension F I n u v S) :
    ProperExtension F (I \ {u}) n v S := by
  refine ⟨?_, hS.2⟩
  intro p hp
  obtain ⟨⟨hi, hneV⟩, hw, hneU, hb⟩ := hS.1 p hp
  exact ⟨⟨hi, hneU⟩, hw, hneV, hb⟩

/-- The old colors whose alternatives to `g` need a blocker. -/
def demand (F : C → Set ℕ) (t : ℕ) (g c : C) : Prop :=
  c ≠ g ∧ SumFree (insert t (F c))

/-- One assignment hits a demand when it is a blocker of that color. -/
def hits (F : C → Set ℕ) (n t : ℕ) (c : C) (j : Fin (2 * n + 2)) : Prop :=
  Blocker (F c) n t j.val

/-- The intended color remains legal at both blanks. -/
def keepsColor (F : C → Set ℕ) (n u v : ℕ) (g : C) (S : Assignments C n) : Prop :=
  SumFree (insert u (extended F S g)) ∧ SumFree (insert v (extended F S g))

/-- Both individually legal lists consist of the one intended color. -/
def onlyCommonColor (F : C → Set ℕ) (n u v : ℕ) (g : C) (S : Assignments C n) : Prop :=
  keepsColor F n u v g S ∧
    ∀ c, c ≠ g → ¬ SumFree (insert u (extended F S c)) ∧
      ¬ SumFree (insert v (extended F S c))

private theorem extended_mono {F : C → Set ℕ} {n : ℕ} {S T : Assignments C n}
    (h : S ⊆ T) (c : C) : extended F S c ⊆ extended F T c := by
  intro x hx
  rcases hx with hx | ⟨j, hj, he⟩
  · exact Or.inl hx
  · exact Or.inr ⟨j, h hj, he⟩

private theorem sumFree_insert_of_subset {A B : Set ℕ} {t : ℕ} (hAB : A ⊆ B)
    (hB : SumFree (insert t B)) : SumFree (insert t A) := by
  have hsub : insert t A ⊆ insert t B := Set.insert_subset_insert hAB
  exact fun x hx y hy hxy => hB x (hsub hx) y (hsub hy) (hsub hxy)

private theorem properExtension_mono {F : C → Set ℕ} {I : Set ℕ} {n t : ℕ}
    {S T : Assignments C n} (h : S ⊆ T) (hT : ProperExtension F I n t T) :
    ProperExtension F I n t S := by
  refine ⟨fun p hp => hT.1 p (h hp), ?_, ?_⟩
  · intro c a ha b hb hab
    exact hT.2.1 c a (extended_mono h c ha) b (extended_mono h c hb)
      (extended_mono h c hab)
  · intro c d hcd
    exact Disjoint.mono (extended_mono h c) (extended_mono h d) (hT.2.2 c d hcd)

private theorem keepsColor_mono {F : C → Set ℕ} {n u v : ℕ} {g : C}
    {S T : Assignments C n} (h : S ⊆ T) (hg : keepsColor F n u v g T) :
    keepsColor F n u v g S :=
  ⟨sumFree_insert_of_subset (extended_mono h g) hg.1,
    sumFree_insert_of_subset (extended_mono h g) hg.2⟩

private theorem covered_iff {F : C → Set ℕ} {I : Set ℕ} {n t : ℕ} {g : C}
    (ht : InWindow n t) (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1)
    {S : Assignments C n} (hS : ProperExtension F I n t S) :
    Covered (demand F t g) (hits F n t) S ↔
      ∀ c, c ≠ g → ¬ SumFree (insert t (extended F S c)) := by
  classical
  have hexact (c : C) (hc : SumFree (insert t (F c))) :
      ¬ SumFree (insert t (extended F S c)) ↔
        ∃ j, (c, j) ∈ S ∧ hits F n t c j := by
    have hblocked : ¬ SumFree (insert t (extended F S c)) ↔
        ∃ s ∈ newSites S c, Blocker (F c) n t s := by
      apply blocked_iff ht (hF c) _ hc (hS.2.1 c)
      rintro x ⟨j, hj, rfl⟩
      obtain ⟨_, hw, he, hblank⟩ := hS.1 _ hj
      exact ⟨hw, he, hblank c⟩
    rw [hblocked]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, hb⟩
      exact ⟨j, hj, hb⟩
    · rintro ⟨j, hj, hb⟩
      exact ⟨j.val, ⟨j, hj, rfl⟩, hb⟩
  constructor
  · intro h c hcg
    by_cases hc : SumFree (insert t (F c))
    · exact (hexact c hc).mpr (h c ⟨hcg, hc⟩)
    · intro he
      exact hc (sumFree_insert_of_subset (fun _ hx => Or.inl hx) he)
  · intro h c hc
    exact (hexact c hc.2).mp (h c hc.1)

theorem onlyCommonColor_iff_covers {F : C → Set ℕ} {I : Set ℕ} {n u v : ℕ} {g : C}
    (hu : InWindow n u) (hv : InWindow n v)
    (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1)
    {S : Assignments C n} (hS : ProperPairExtension F I n u v S) :
    onlyCommonColor F n u v g S ↔ keepsColor F n u v g S ∧
      Covers (demand F u g) (demand F v g) (hits F n u) (hits F n v) S := by
  have hcu := covered_iff (g := g) hu hF hS
  have hcv := covered_iff (g := g) hv hF (properPairExtension_right hS)
  unfold onlyCommonColor Covers
  rw [hcu, hcv]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, fun c hc => (hh c hc).1, fun c hc => (hh c hc).2⟩
  · rintro ⟨h, ha, hb⟩
    exact ⟨h, fun c hc => ⟨ha c hc, hb c hc⟩⟩

/-- The minimal proper new assignments leaving just one color legal at the
two targets. The family of subsets uses the same original fixed state. -/
def MinimalCommonColor (F : C → Set ℕ) (I : Set ℕ) (n u v : ℕ) (g : C)
    (S : Assignments C n) : Prop :=
  ProperPairExtension F I n u v S ∧ onlyCommonColor F n u v g S ∧
    ∀ T, T ⊂ S → ¬ (ProperPairExtension F I n u v T ∧ onlyCommonColor F n u v g T)

/-- Once the surviving color is kept legal, minimality is exactly the
two-demand witness condition. Properness and preservation of that color
pass to every subset of the chosen assignments. -/
theorem minimalCommonColor_iff {F : C → Set ℕ} {I : Set ℕ} {n u v : ℕ} {g : C}
    (hu : InWindow n u) (hv : InWindow n v)
    (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1) (S : Assignments C n) :
    MinimalCommonColor F I n u v g S ↔ ProperPairExtension F I n u v S ∧
      keepsColor F n u v g S ∧
      MinimalCover (demand F u g) (demand F v g) (hits F n u) (hits F n v) S := by
  classical
  constructor
  · rintro ⟨hp, hc, hm⟩
    obtain ⟨hg, hcov⟩ := (onlyCommonColor_iff_covers hu hv hF hp).mp hc
    refine ⟨hp, hg, hcov, ?_⟩
    intro T hT hcovT
    by_contra hne
    have hpT := properExtension_mono hT hp
    have hgT := keepsColor_mono hT hg
    exact hm T (Finset.ssubset_iff_subset_ne.mpr ⟨hT, hne⟩)
      ⟨hpT, (onlyCommonColor_iff_covers hu hv hF hpT).mpr ⟨hgT, hcovT⟩⟩
  · rintro ⟨hp, hg, hm⟩
    refine ⟨hp, (onlyCommonColor_iff_covers hu hv hF hp).mpr ⟨hg, hm.1⟩, ?_⟩
    intro T hT ⟨hpT, hcT⟩
    have he := hm.2 T hT.1 ((onlyCommonColor_iff_covers hu hv hF hpT).mp hcT).2
    exact (Finset.ssubset_iff_subset_ne.mp hT).2 he

/-- Every minimal obstruction splits into its original left witnesses
and the witnesses needed to finish covering the right. -/
theorem minimalCommonColor_iff_leftFirst {F : C → Set ℕ} {I : Set ℕ} {n u v : ℕ}
    {g : C} (hu : InWindow n u) (hv : InWindow n v)
    (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1) (S : Assignments C n) :
    MinimalCommonColor F I n u v g S ↔ ProperPairExtension F I n u v S ∧
      keepsColor F n u v g S ∧
      ∃ A B, LeftFirst (demand F u g) (demand F v g) (hits F n u) (hits F n v) S A B := by
  rw [minimalCommonColor_iff hu hv hF S, minimalCover_iff_leftFirst]

section Count

variable [Fintype C]

/-- The admissible choices for the first stage of the two-target cover. -/
noncomputable def leftChoices (F : C → Set ℕ) (I : Set ℕ) (n u v : ℕ) (g : C) :
    Finset (Assignments C n) :=
  Finset.univ.filter fun A => Selection (demand F u g) (hits F n u) A ∧
    ProperPairExtension F I n u v A ∧ keepsColor F n u v g A

/-- A right choice hits an outstanding demand in the original state.
Its legality is tested after all the left choices have been installed. -/
noncomputable def rightChoices (F : C → Set ℕ) (I : Set ℕ) (n u v : ℕ) (g : C)
    (A : Assignments C n) (c : {c // Remaining (demand F v g) (hits F n v) A c}) :
    Finset (Fin (2 * n + 2)) :=
  Finset.univ.filter fun j => hits F n v c.val j ∧
    ¬ (demand F u g c.val ∧ hits F n u c.val j) ∧
    ProperPairExtension F I n u v (insert (c.val, j) A)

omit [Fintype C] in
private theorem stage_proper {F : C → Set ℕ} {I : Set ℕ} {n u v : ℕ} {g : C}
    {S A B : Assignments C n}
    (h : LeftFirst (demand F u g) (demand F v g) (hits F n u) (hits F n v) S A B)
    (hA : ProperPairExtension F I n u v A)
    (hB : ∀ c j, (c, j) ∈ B → ProperPairExtension F I n u v (insert (c, j) A)) :
    ProperPairExtension F I n u v S := by
  classical
  have hmem (c : C) (x : ℕ) :
      x ∈ extended F S c ↔ x ∈ extended F A c ∨ x ∈ newSites B c := by
    constructor
    · rintro (hx | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · rcases (h.1 c j).mp hj with ha | hb
        · exact Or.inl (Or.inr ⟨j, ha, rfl⟩)
        · exact Or.inr ⟨j, hb, rfl⟩
    · rintro ((hx | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨j, (h.1 c j).mpr (Or.inl hj), rfl⟩
      · exact Or.inr ⟨j, (h.1 c j).mpr (Or.inr hj), rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, j⟩ hj
    rcases (h.1 c j).mp hj with ha | hb
    · exact hA.1 _ ha
    · exact (hB c j hb).1 _ (Finset.mem_insert_self _ _)
  · intro c
    by_cases hb : ∃ j, (c, j) ∈ B
    · obtain ⟨j, hj⟩ := hb
      have hs : extended F S c ⊆ extended F (insert (c, j) A) c := by
        intro x hx
        rcases (hmem c x).mp hx with ha | ⟨k, hk, rfl⟩
        · exact extended_mono (Finset.subset_insert _ _) c ha
        · have hright := h.2.2.1.2 c j hj
          have hkj := (h.2.2.1.1 c hright.1).unique
            ⟨hk, (h.2.2.1.2 c k hk).2⟩ ⟨hj, hright.2⟩
          subst k
          exact Or.inr ⟨j, Finset.mem_insert_self _ _, rfl⟩
      exact fun x hx y hy hxy => (hB c j hj).2.1 c x (hs hx) y (hs hy) (hs hxy)
    · have hs : extended F S c ⊆ extended F A c := by
        intro x hx
        rcases (hmem c x).mp hx with ha | ⟨j, hj, _⟩
        · exact ha
        · exact (hb ⟨j, hj⟩).elim
      exact fun x hx y hy hxy => hA.2.1 c x (hs hx) y (hs hy) (hs hxy)
  · intro c d hcd
    apply Set.disjoint_left.mpr
    intro x hx hd
    rcases (hmem c x).mp hx with hc | ⟨j, hj, hjx⟩ <;>
      rcases (hmem d x).mp hd with hd | ⟨k, hk, he⟩
    · exact Set.disjoint_left.mp (hA.2.2 c d hcd) hc hd
    · subst x
      exact Set.disjoint_left.mp ((hB d k hk).2.2 c d hcd)
        (extended_mono (Finset.subset_insert _ _) c hc)
        (Or.inr ⟨k, Finset.mem_insert_self _ _, rfl⟩)
    · subst x
      exact Set.disjoint_left.mp ((hB c j hj).2.2 c d hcd)
        (Or.inr ⟨j, Finset.mem_insert_self _ _, rfl⟩)
        (extended_mono (Finset.subset_insert _ _) d hd)
    · subst x
      have hdisj : Disjoint (F c) (F d) :=
        Disjoint.mono (fun _ hf => Or.inl hf) (fun _ hf => Or.inl hf) (hA.2.2 c d hcd)
      exact Set.disjoint_left.mp (blockers_disjoint hdisj)
        (h.2.2.1.2 c j hj).2 (he.symm ▸ (h.2.2.1.2 d k hk).2)

/-- Sum over the first-stage covers and multiply the sizes of the remaining
right-hand lists. Each right-hand legality check sees the whole first stage.
Disjointness of blockers at the right target prevents inter-color
collisions between those right-hand choices. -/
theorem card_minimalCommonColor {F : C → Set ℕ} {I : Set ℕ} {n u v : ℕ} {g : C}
    (hu : InWindow n u) (hv : InWindow n v)
    (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1) :
    (Finset.univ.filter fun S => MinimalCommonColor F I n u v g S).card =
      ∑ A ∈ leftChoices F I n u v g, ∏ c, (rightChoices F I n u v g A c).card := by
  classical
  let P : Assignments C n → Prop := fun S =>
    ProperPairExtension F I n u v S ∧ keepsColor F n u v g S
  have hcount := card_minimalCover_filter (L := demand F u g) (R := demand F v g)
    (H := hits F n u) (K := hits F n v) P (leftChoices F I n u v g)
    (rightChoices F I n u v g)
  calc
    _ = (Finset.univ.filter fun S =>
      MinimalCover (demand F u g) (demand F v g) (hits F n u) (hits F n v) S ∧ P S).card := by
        congr 1
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          minimalCommonColor_iff hu hv hF S, P]
        tauto
    _ = _ := by
      convert hcount ?_ ?_ ?_ using 1
      · congr 1
        ext S
        simp only [Finset.mem_filter]

      · intro A ha
        exact (Finset.mem_filter.mp ha).2.1
      · intro A _ c j hj
        exact ⟨(Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2.1⟩
      · intro S A B h
        have hAS : A ⊆ S := fun ⟨c, j⟩ hj => (h.1 c j).mpr (Or.inl hj)
        constructor
        · rintro ⟨hS, hg⟩
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1,
            properExtension_mono hAS hS, keepsColor_mono hAS hg⟩, ?_⟩
          intro c j hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.2.2.1.2 _ _ hj).2,
            h.2.2.2 _ _ hj, properExtension_mono ?_ hS⟩
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact (h.1 _ _).mpr (Or.inr hj)
          · exact hAS hp
        · rintro ⟨hA, hB⟩
          obtain ⟨_, hp, hg⟩ := (Finset.mem_filter.mp hA).2
          refine ⟨stage_proper h hp ?_, ?_⟩
          · intro c j hj
            have hr := (h.2.2.1.2 c j hj).1
            exact (Finset.mem_filter.mp (hB ⟨c, hr⟩ j hj)).2.2.2
          · have he : extended F S g = extended F A g := by
              apply Set.Subset.antisymm ?_ (extended_mono hAS g)
              rintro x (hf | ⟨j, hj, rfl⟩)
              · exact Or.inl hf
              · rcases (h.1 g j).mp hj with ha | hb
                · exact Or.inr ⟨j, ha, rfl⟩
                · exact ((h.2.2.1.2 g j hb).1.1.1 rfl).elim
            simpa only [keepsColor, he] using hg

end Count

end ClassicalSchur.TwoSidedBlockers
