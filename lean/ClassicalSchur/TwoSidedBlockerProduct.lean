/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TwoSidedBlockers

/-!
# Counting two-sided hole obstructions

The old classes and any already assigned window sites are fixed. The proof
counts the one-per-color choices supplied by the arithmetic theorem.
-/

namespace ClassicalSchur.TwoSidedBlockers

open scoped BigOperators

variable {C : Type*} [Fintype C]

/-- A stored assignment uses an absolute site bounded by the end of the window. -/
abbrev Assignments (C : Type*) (n : ℕ) := Finset (C × Fin (2 * n + 2))

/-- The additional sites with color `c`. -/
def newSites {n : ℕ} (S : Assignments C n) (c : C) : Set ℕ :=
  {s | ∃ j, (c, j) ∈ S ∧ s = j.val}

/-- The classes after the stored assignments have been inserted. -/
def extended {n : ℕ} (F : C → Set ℕ) (S : Assignments C n) (c : C) : Set ℕ :=
  F c ∪ newSites S c

/-- An assignment is in the window, distinct from the target and still blank. -/
def available (F : C → Set ℕ) (n t s : ℕ) : Prop :=
  InWindow n s ∧ s ≠ t ∧ ∀ c, s ∉ F c

/-- A proper extension by new window assignments leaving the target blank. -/
def ProperExtension (F : C → Set ℕ) (I : Set ℕ) (n t : ℕ) (S : Assignments C n) : Prop :=
  (∀ p ∈ S, p.2.val ∈ I ∧ available F n t p.2.val) ∧
    (∀ c, SumFree (extended F S c)) ∧
    (∀ c d, c ≠ d → Disjoint (extended F S c) (extended F S d))

/-- The colors that can be inserted at the target in the original fixed state. -/
noncomputable def legalColors (F : C → Set ℕ) (t : ℕ) : Finset C :=
  by classical exact Finset.univ.filter (fun c => SumFree (insert t (F c)))

/-- Every possible new blocker, tested against the entire fixed state. -/
noncomputable def blockerChoices (F : C → Set ℕ) (I : Set ℕ) (n t : ℕ)
    (c : {a // a ∈ legalColors F t}) : Finset (Fin (2 * n + 2)) :=
  by
    classical
    exact Finset.univ.filter (fun s =>
      s.val ∈ I ∧ (∀ a, s.val ∉ F a) ∧ Blocker (F c.val) n t s.val)

/-- No color can be inserted at the blank target. -/
def Unfillable (F : C → Set ℕ) (n t : ℕ) (S : Assignments C n) : Prop :=
  ∀ c, ¬ SumFree (insert t (extended F S c))

/-- Minimality is relative to the fixed state, among all assignments in the window. -/
def MinimalExtensionObstruction (F : C → Set ℕ) (I : Set ℕ) (n t : ℕ)
    (S : Assignments C n) : Prop :=
  ProperExtension F I n t S ∧ Unfillable F n t S ∧
    ∀ R, R ⊂ S → ¬ (ProperExtension F I n t R ∧ Unfillable F n t R)

private noncomputable def selection (F : C → Set ℕ) (n t : ℕ)
    (f : {c // c ∈ legalColors F t} → Fin (2 * n + 2)) : Assignments C n :=
  by classical exact Finset.univ.image (fun c => (c.val, f c))

private theorem mem_selection {F : C → Set ℕ} {n t : ℕ}
    {f : {c // c ∈ legalColors F t} → Fin (2 * n + 2)}
    {c : {c // c ∈ legalColors F t}} {j : Fin (2 * n + 2)} :
    (c.val, j) ∈ selection F n t f ↔ j = f c := by
  classical
  constructor
  · intro hm
    obtain ⟨d, _, heq⟩ := Finset.mem_image.mp hm
    obtain ⟨hd, hj⟩ := Prod.mk.inj heq
    have hd' : d = c := Subtype.val_injective hd
    exact hj.symm.trans (congrArg f hd')
  · intro h
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, by simp [h]⟩

private theorem selection_injective (F : C → Set ℕ) (n t : ℕ) :
    Function.Injective (selection F n t) := by
  intro f g h
  funext c
  exact mem_selection.mp (h ▸ (mem_selection (c := c) (f := f)).mpr rfl)

omit [Fintype C] in
private theorem sumFree_of_subset {A B : Set ℕ} (hs : A ⊆ B)
    (hB : SumFree B) : SumFree A :=
  fun a ha b hb hab => hB a (hs ha) b (hs hb) (hs hab)

private theorem mem_legalColors {F : C → Set ℕ} {t : ℕ} {c : C} :
    c ∈ legalColors F t ↔ SumFree (insert t (F c)) := by
  classical
  simp [legalColors]

private theorem mem_blockerChoices {F : C → Set ℕ} {I : Set ℕ} {n t : ℕ}
    {c : {a // a ∈ legalColors F t}} {s : Fin (2 * n + 2)} :
    s ∈ blockerChoices F I n t c ↔ s.val ∈ I ∧ (∀ a, s.val ∉ F a) ∧ Blocker (F c.val) n t s.val := by
  classical
  simp [blockerChoices]

theorem unfillable_iff_blockers {F : C → Set ℕ} {I : Set ℕ} {n t : ℕ}
    (ht : InWindow n t) (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1)
    {S : Assignments C n} (hS : ProperExtension F I n t S) :
    Unfillable F n t S ↔
      ∀ c : {a // a ∈ legalColors F t}, ∃ j ∈ blockerChoices F I n t c, (c.val, j) ∈ S := by
  classical
  have hexact (c : {a // a ∈ legalColors F t}) :
      ¬ SumFree (insert t (extended F S c.val)) ↔
        ∃ s ∈ newSites S c.val, Blocker (F c.val) n t s := by
    apply blocked_iff ht (hF c.val) _ (mem_legalColors.mp c.property) (hS.2.1 c.val)
    rintro s ⟨j, hj, rfl⟩
    obtain ⟨hw, hne, hblank⟩ := (hS.1 _ hj).2
    exact ⟨hw, hne, hblank _⟩
  constructor
  · intro hunfilled c
    obtain ⟨_, ⟨j, hj, rfl⟩, hb⟩ := (hexact c).mp (hunfilled c.val)
    exact ⟨j, mem_blockerChoices.mpr ⟨(hS.1 _ hj).1, (hS.1 _ hj).2.2.2, hb⟩, hj⟩
  · intro hblocked c
    by_cases hc : c ∈ legalColors F t
    · obtain ⟨j, hj, hm⟩ := hblocked ⟨c, hc⟩
      exact (hexact ⟨c, hc⟩).mpr ⟨j.val, ⟨j, hm, rfl⟩, (mem_blockerChoices.mp hj).2.2⟩
    · intro h
      apply hc
      apply mem_legalColors.mpr
      apply sumFree_of_subset _ h
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Or.inl hx)

private theorem selection_proper {F : C → Set ℕ} {I : Set ℕ} {n t : ℕ}
    (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1)
    (hgood : ∀ c, SumFree (F c))
    (hdisj : ∀ c d, c ≠ d → Disjoint (F c) (F d))
    (f : {c // c ∈ legalColors F t} → Fin (2 * n + 2))
    (hf : ∀ c, f c ∈ blockerChoices F I n t c) :
    ProperExtension F I n t (selection F n t f) := by
  classical
  let S := selection F n t f
  have hevery {c : C} {j : Fin (2 * n + 2)} (hp : (c, j) ∈ S) :
      j.val ∈ I ∧ (∀ a, j.val ∉ F a) ∧ Blocker (F c) n t j.val := by
    unfold S selection at hp
    obtain ⟨d, _, heq⟩ := Finset.mem_image.mp hp
    change (d.val, f d) = (c, j) at heq
    have h := mem_blockerChoices.mp (hf d)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact h
  have hnew {c : C} {s : ℕ} (hs : s ∈ newSites S c) :
      s ∈ I ∧ (∀ a, s ∉ F a) ∧ Blocker (F c) n t s := by
    obtain ⟨j, hj, rfl⟩ := hs
    exact hevery hj
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, j⟩ hj
    obtain ⟨hi, hb, hw, hne, _⟩ := hevery hj
    exact ⟨hi, hw, hne, hb⟩
  · intro c
    exact realize (hF c) (hgood c) (fun _ hs => (hnew hs).2.2)
  · intro c d hcd
    apply Set.disjoint_left.mpr
    intro s hs hd
    rcases hs with hs | hs <;> rcases hd with hd | hd
    · exact Set.disjoint_left.mp (hdisj c d hcd) hs hd
    · exact (hnew hd).2.1 c hs
    · exact (hnew hs).2.1 d hd
    · exact Set.disjoint_left.mp (blockers_disjoint (hdisj c d hcd))
        (hnew hs).2.2 (hnew hd).2.2

private theorem minimal_iff_selection {F : C → Set ℕ} {I : Set ℕ} {n t : ℕ}
    (ht : InWindow n t) (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1)
    (hgood : ∀ c, SumFree (F c))
    (hdisj : ∀ c d, c ≠ d → Disjoint (F c) (F d))
    (S : Assignments C n) :
    MinimalExtensionObstruction F I n t S ↔
      ∃ f, (∀ c, f c ∈ blockerChoices F I n t c) ∧ S = selection F n t f := by
  classical
  constructor
  · rintro ⟨hS, hu, hm⟩
    have hc := (unfillable_iff_blockers ht hF hS).mp hu
    let f : {c // c ∈ legalColors F t} → Fin (2 * n + 2) := fun c => Classical.choose (hc c)
    have hf (c : {c // c ∈ legalColors F t}) := Classical.choose_spec (hc c)
    have hallowed : ∀ c, f c ∈ blockerChoices F I n t c := fun c => (hf c).1
    have hsub : selection F n t f ⊆ S := by
      intro p hp
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
      exact (hf c).2
    refine ⟨f, hallowed, ?_⟩
    by_contra hne
    have hstrict := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩
    have hp := selection_proper hF hgood hdisj f hallowed
    apply hm _ hstrict
    refine ⟨hp, (unfillable_iff_blockers ht hF hp).mpr ?_⟩
    intro c
    exact ⟨f c, hallowed c, mem_selection.mpr rfl⟩
  · rintro ⟨f, hf, rfl⟩
    have hp := selection_proper hF hgood hdisj f hf
    refine ⟨hp, (unfillable_iff_blockers ht hF hp).mpr ?_, ?_⟩
    · intro c
      exact ⟨f c, hf c, mem_selection.mpr rfl⟩
    · intro R hR ⟨hproper, hunfillable⟩
      obtain ⟨p, hpS, hpR⟩ := (Finset.ssubset_iff_of_subset hR.1).mp hR
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hpS
      obtain ⟨j, _, hj⟩ := (unfillable_iff_blockers ht hF hproper).mp hunfillable c
      have heq : j = f c := mem_selection.mp (hR.1 hj)
      exact hpR (by simpa only [heq] using hj)

/-- The number of minimal proper sets of new window assignments obstructing
the target is the product of blocker counts over initially legal colors. -/
theorem card_minimalExtensionObstructions {F : C → Set ℕ} {I : Set ℕ} {n t : ℕ}
    (ht : InWindow n t) (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1)
    (hgood : ∀ c, SumFree (F c))
    (hdisj : ∀ c d, c ≠ d → Disjoint (F c) (F d)) :
    (by
      classical
      exact (Finset.univ.filter (MinimalExtensionObstruction F I n t)).card) =
      ∏ c, (blockerChoices F I n t c).card := by
  classical
  have hsets : Finset.univ.filter (MinimalExtensionObstruction F I n t) =
      (Fintype.piFinset (blockerChoices F I n t)).image (selection F n t) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fintype.mem_piFinset]
    simpa only [eq_comm] using minimal_iff_selection ht hF hgood hdisj S
  rw [hsets, Finset.card_image_iff.mpr (selection_injective F n t).injOn]
  exact Fintype.card_piFinset _

end ClassicalSchur.TwoSidedBlockers
