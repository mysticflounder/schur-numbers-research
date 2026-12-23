import ClassicalSchur.SingleHole
import Mathlib

/-!
Single-hole blocker product and its connection to proper partial continuations.
See coloring-model/future-blockers.md, Future blockers of a single hole.
-/

namespace ClassicalSchur.SingleHoleProduct

open Finset
open scoped BigOperators

variable {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]

/-- A partial assignment has an admissible offset for every legal color. -/
def Covers (B : C → Finset X) (S : Finset (C × X)) : Prop :=
  (∀ p ∈ S, p.2 ∈ B p.1) ∧ ∀ c, ∃ x, (c, x) ∈ S

/-- An inclusion-minimal admissible cover. -/
def MinimalCover (B : C → Finset X) (S : Finset (C × X)) : Prop :=
  Covers B S ∧ ∀ T, T ⊂ S → ¬ Covers B T

/-- The partial assignment selecting one offset at each legal color. -/
def selection (f : C → X) : Finset (C × X) :=
  Finset.univ.image (fun c => (c, f c))

omit [Fintype X] in
@[simp] theorem mem_selection {f : C → X} {c : C} {x : X} :
    (c, x) ∈ selection f ↔ x = f c := by
  simp [selection, Prod.mk.injEq, eq_comm]

omit [Fintype X] in
theorem selection_injective : Function.Injective (selection (C := C) (X := X)) := by
  intro f g h
  funext c
  have hm : (c, f c) ∈ selection g := h ▸ (mem_selection.mpr rfl)
  exact mem_selection.mp hm

omit [Fintype X] in
theorem selection_minimal {B : C → Finset X} {f : C → X}
    (hf : ∀ c, f c ∈ B c) : MinimalCover B (selection f) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases p with ⟨c, x⟩
    have hx := mem_selection.mp hp
    simpa [hx] using hf c
  · intro c
    exact ⟨f c, mem_selection.mpr rfl⟩
  · intro T hT hcover
    obtain ⟨p, hpS, hpT⟩ := (Finset.ssubset_iff_of_subset hT.1).mp hT
    rcases p with ⟨c, x⟩
    obtain ⟨y, hy⟩ := hcover.2 c
    have hx : x = f c := mem_selection.mp hpS
    have hy' : y = f c := mem_selection.mp (hT.1 hy)
    have : x = y := hx.trans hy'.symm
    apply hpT
    rw [this]
    exact hy

omit [Fintype X] in
theorem minimal_eq_selection {B : C → Finset X} {S : Finset (C × X)}
    (hS : MinimalCover B S) : ∃ f : C → X, (∀ c, f c ∈ B c) ∧ S = selection f := by
  classical
  let f : C → X := fun c => Classical.choose (hS.1.2 c)
  have hfmem : ∀ c, (c, f c) ∈ S := fun c => Classical.choose_spec (hS.1.2 c)
  have hf : ∀ c, f c ∈ B c := fun c => hS.1.1 (c, f c) (hfmem c)
  have hsub : selection f ⊆ S := by
    intro p hp
    rcases p with ⟨c, x⟩
    have hx := mem_selection.mp hp
    simpa [hx] using hfmem c
  have heq : selection f = S := by
    by_contra hne
    have hproper : selection f ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    exact hS.2 _ hproper (selection_minimal hf).1
  exact ⟨f, hf, heq.symm⟩

omit [Fintype X] in
/-- Every minimal cover is exactly one legal blocker per color. -/
theorem minimalCover_iff {B : C → Finset X} {S : Finset (C × X)} :
    MinimalCover B S ↔ ∃ f : C → X, (∀ c, f c ∈ B c) ∧ S = selection f := by
  constructor
  · exact minimal_eq_selection
  · rintro ⟨f, hf, rfl⟩
    exact selection_minimal hf

/-- The finite set of inclusion-minimal admissible covers. -/
noncomputable def minimalCovers (B : C → Finset X) : Finset (Finset (C × X)) := by
  classical
  exact Finset.univ.filter (MinimalCover B)

/-- There are exactly the product of the per-color numbers of offsets. -/
theorem card_minimalCovers (B : C → Finset X) :
    (minimalCovers B).card = ∏ c, (B c).card := by
  classical
  have hset : minimalCovers B = (Fintype.piFinset B).image selection := by
    ext S
    simp only [minimalCovers, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fintype.mem_piFinset]
    simpa only [eq_comm] using (minimalCover_iff (B := B) (S := S))
  rw [hset, Finset.card_image_iff.mpr]
  · exact Fintype.card_piFinset B
  · exact selection_injective.injOn

/-- Every legal color has one of its admissible blockers among the assignments. -/
def Blocked (B : C → Finset X) (S : Finset (C × X)) : Prop :=
  ∀ c, ∃ x ∈ B c, (c, x) ∈ S

/-- A proper partial assignment that blocks every legal color, minimally. -/
def MinimalObstruction (B : C → Finset X) (Proper : Finset (C × X) → Prop)
    (S : Finset (C × X)) : Prop :=
  Proper S ∧ Blocked B S ∧ ∀ T, T ⊂ S → ¬ (Proper T ∧ Blocked B T)

omit [Fintype X] in
/-- Given simultaneous realization of all one-per-color choices, every minimal
proper obstruction is exactly such a choice. The `Blocked` predicate is the
input to be justified by the single-hole arithmetic theorem. -/
theorem minimalObstruction_iff_minimalCover
    (B : C → Finset X) (Proper : Finset (C × X) → Prop)
    (hreal : ∀ f : C → X, (∀ c, f c ∈ B c) → Proper (selection f))
    (S : Finset (C × X)) : MinimalObstruction B Proper S ↔ MinimalCover B S := by
  classical
  constructor
  · intro ⟨hproper, hblocked, hminimal⟩
    let f : C → X := fun c => Classical.choose (hblocked c)
    have hf : ∀ c, f c ∈ B c := fun c => (Classical.choose_spec (hblocked c)).1
    have hmem : ∀ c, (c, f c) ∈ S := fun c => (Classical.choose_spec (hblocked c)).2
    have hsub : selection f ⊆ S := by
      intro p hp
      rcases p with ⟨c, x⟩
      have hx := mem_selection.mp hp
      simpa [hx] using hmem c
    have heq : selection f = S := by
      by_contra hne
      have hstrict : selection f ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      apply hminimal _ hstrict
      refine ⟨hreal f hf, ?_⟩
      intro c
      exact ⟨f c, hf c, mem_selection.mpr rfl⟩
    rw [← heq]
    exact selection_minimal hf
  · intro hmin
    obtain ⟨f, hf, rfl⟩ := minimal_eq_selection hmin
    refine ⟨hreal f hf, ?_, ?_⟩
    · intro c
      exact ⟨f c, hf c, mem_selection.mpr rfl⟩
    · intro T hT ⟨_, hb⟩
      apply (selection_minimal hf).2 T hT
      constructor
      · intro p hp
        exact (selection_minimal hf).1.1 p (hT.1 hp)
      · intro c
        obtain ⟨x, _, hx⟩ := hb c
        exact ⟨x, hx⟩

/-- The product count for minimally obstructing proper partial assignments,
conditional only on the separately established simultaneous-realization lemma. -/
theorem card_minimalObstructions
    (B : C → Finset X) (Proper : Finset (C × X) → Prop)
    (hreal : ∀ f : C → X, (∀ c, f c ∈ B c) → Proper (selection f)) :
    (minimalCovers B).card = ∏ c, (B c).card ∧
      ∀ S, MinimalObstruction B Proper S ↔ S ∈ minimalCovers B := by
  classical
  refine ⟨card_minimalCovers B, ?_⟩
  intro S
  rw [minimalObstruction_iff_minimalCover B Proper hreal]
  simp [minimalCovers]

/-- With no legal colors the empty assignment is the sole obstruction. -/
theorem card_minimalCovers_of_no_colors [IsEmpty C] (B : C → Finset X) :
    (minimalCovers B).card = 1 := by
  rw [card_minimalCovers]
  simp

/-- An empty blocker set for a legal color leaves no obstructions. -/
theorem card_minimalCovers_of_empty_factor (B : C → Finset X)
    (c : C) (hc : B c = ∅) : (minimalCovers B).card = 0 := by
  rw [card_minimalCovers]
  apply Finset.prod_eq_zero (Finset.mem_univ c)
  simp [hc]

section GeneralAssignments

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- One assignment for each legal color, embedded among all colors. -/
def embeddedSelection (e : C ↪ K) (f : C → X) : Finset (K × X) :=
  Finset.univ.image (fun c => (e c, f c))

omit [DecidableEq C] [Fintype X] [Fintype K] in
@[simp] theorem mem_embeddedSelection {e : C ↪ K} {f : C → X} {c : C} {x : X} :
    (e c, x) ∈ embeddedSelection e f ↔ x = f c := by
  simp only [embeddedSelection, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨d, hdc, hxd⟩
    have h : d = c := e.injective hdc
    simpa [h] using hxd.symm
  · intro h
    exact ⟨c, rfl, h.symm⟩

omit [DecidableEq C] [Fintype X] [Fintype K] in
theorem embeddedSelection_injective (e : C ↪ K) :
    Function.Injective (embeddedSelection (X := X) e) := by
  intro f g h
  funext c
  have hm : (e c, f c) ∈ embeddedSelection e g := h ▸ mem_embeddedSelection.mpr rfl
  exact mem_embeddedSelection.mp hm

/-- Every legal color is blocked by a selected admissible offset. -/
def EmbeddedBlocked (e : C ↪ K) (B : C → Finset X) (S : Finset (K × X)) : Prop :=
  ∀ c, ∃ x ∈ B c, (e c, x) ∈ S

/-- Inclusion-minimal proper obstruction among arbitrary future assignments,
including colors that are illegal at the hole and non-blocking offsets. -/
def EmbeddedMinimalObstruction (e : C ↪ K) (B : C → Finset X)
    (Proper : Finset (K × X) → Prop) (S : Finset (K × X)) : Prop :=
  Proper S ∧ EmbeddedBlocked e B S ∧
    ∀ T, T ⊂ S → ¬ (Proper T ∧ EmbeddedBlocked e B T)

omit [DecidableEq C] [Fintype X] [Fintype K] in
/-- A minimal proper obstruction contains exactly one admissible blocker per
legal color, assuming simultaneous realization of all such choices. -/
theorem embeddedMinimal_iff_selection (e : C ↪ K) (B : C → Finset X)
    (Proper : Finset (K × X) → Prop)
    (hreal : ∀ f : C → X, (∀ c, f c ∈ B c) → Proper (embeddedSelection e f))
    (S : Finset (K × X)) :
    EmbeddedMinimalObstruction e B Proper S ↔
      ∃ f : C → X, (∀ c, f c ∈ B c) ∧ S = embeddedSelection e f := by
  classical
  constructor
  · intro ⟨_, hblocked, hminimal⟩
    let f : C → X := fun c => Classical.choose (hblocked c)
    have hf : ∀ c, f c ∈ B c := fun c => (Classical.choose_spec (hblocked c)).1
    have hmem : ∀ c, (e c, f c) ∈ S := fun c => (Classical.choose_spec (hblocked c)).2
    have hsub : embeddedSelection e f ⊆ S := by
      intro p hp
      simp only [embeddedSelection, Finset.mem_image, Finset.mem_univ, true_and] at hp
      obtain ⟨c, rfl⟩ := hp
      exact hmem c
    have heq : embeddedSelection e f = S := by
      by_contra hne
      have hstrict : embeddedSelection e f ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      apply hminimal _ hstrict
      refine ⟨hreal f hf, ?_⟩
      intro c
      exact ⟨f c, hf c, mem_embeddedSelection.mpr rfl⟩
    exact ⟨f, hf, heq.symm⟩
  · rintro ⟨f, hf, rfl⟩
    refine ⟨hreal f hf, ?_, ?_⟩
    · intro c
      exact ⟨f c, hf c, mem_embeddedSelection.mpr rfl⟩
    · intro T hT ⟨_, hb⟩
      obtain ⟨p, hpS, hpT⟩ := (Finset.ssubset_iff_of_subset hT.1).mp hT
      simp only [embeddedSelection, Finset.mem_image, Finset.mem_univ, true_and] at hpS
      obtain ⟨c, rfl⟩ := hpS
      obtain ⟨x, _, hx⟩ := hb c
      have hx' : x = f c := mem_embeddedSelection.mp (hT.1 hx)
      apply hpT
      simpa [hx'] using hx

/-- The number of minimal proper obstructions, with the whole space of future
assignments, is the product of the admissible offsets of the legal colors. -/
theorem card_embeddedMinimalObstructions (e : C ↪ K) (B : C → Finset X)
    (Proper : Finset (K × X) → Prop)
    (hreal : ∀ f : C → X, (∀ c, f c ∈ B c) → Proper (embeddedSelection e f)) :
    (by classical exact (Finset.univ.filter (EmbeddedMinimalObstruction e B Proper)).card) =
      ∏ c, (B c).card := by
  classical
  have heq : Finset.univ.filter (EmbeddedMinimalObstruction e B Proper) =
      (Fintype.piFinset B).image (embeddedSelection e) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fintype.mem_piFinset]
    simpa only [eq_comm] using embeddedMinimal_iff_selection e B Proper hreal S
  rw [heq, Finset.card_image_iff.mpr]
  · exact Fintype.card_piFinset B
  · exact (embeddedSelection_injective e).injOn

end GeneralAssignments

end ClassicalSchur.SingleHoleProduct

namespace ClassicalSchur.SingleHoleProduct

open SingleHole
open scoped BigOperators

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Exact finite set of possible blockers for each legal prefix color. -/
noncomputable def arithmeticBlockers (A : K → Set ℕ) (L : Finset K) (n H : ℕ)
    (c : {k // k ∈ L}) : Finset (Fin (H+1)) := by
  classical
  exact Finset.univ.filter (fun x => BlockerOffset (A c.val) n H x.val)

/-- Each future assignment augments its original prefix color class. -/
def resultingClass (A : K → Set ℕ) (n : ℕ) {H : ℕ}
    (S : Finset (K × Fin (H+1))) (c : K) : Set ℕ :=
  A c ∪ {z | ∃ x : Fin (H+1), (c,x) ∈ S ∧ z = n+x.val}

/-- A partial continuation has no hole assignment and has disjoint sum-free
classes. Every site outside the stored assignments remains blank. -/
def ProperContinuation (A : K → Set ℕ) (n : ℕ) {H : ℕ}
    (S : Finset (K × Fin (H+1))) : Prop :=
  (∀ p ∈ S, 0 < p.2.val) ∧
  (∀ c, SumFree (resultingClass A n S c)) ∧
  (∀ c d, c ≠ d → Disjoint (resultingClass A n S c) (resultingClass A n S d))

/-- Every legal color creates a sum if inserted into the hole. -/
def UnfillableHole (A : K → Set ℕ) (L : Finset K) (n : ℕ) {H : ℕ}
    (S : Finset (K × Fin (H+1))) : Prop :=
  ∀ c : {k // k ∈ L}, ¬ SumFree (insert n (resultingClass A n S c.val))

omit [Fintype K] [DecidableEq K] in
theorem partialClass_of_proper {A : K → Set ℕ} {n H : ℕ}
    (hbound : ∀ c x, x ∈ A c → 0 < x ∧ x < n)
    {S : Finset (K × Fin (H+1))} (hproper : ProperContinuation A n S) (c : K) :
    PartialClass (A c) (resultingClass A n S c) n H := by
  refine ⟨hproper.2.1 c, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact ⟨Or.inl hx, (hbound c x hx).1, (hbound c x hx).2⟩
    · rintro ⟨hx, _, hxlt⟩
      rcases hx with hx | ⟨y, _, hy⟩
      · exact hx
      · have : n ≤ x := by omega
        omega
  · intro x hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · have hh := hbound c x hx
      omega
    · have hpos : 0 < y.val := hproper.1 (c,y) hy
      have hyb := y.isLt
      omega

omit [Fintype K] in
theorem unfillable_iff_embeddedBlocked {A : K → Set ℕ} {L : Finset K} {n H : ℕ}
    (hH : H < n) (hbound : ∀ c x, x ∈ A c → 0 < x ∧ x < n)
    (hlegal : ∀ c : {k // k ∈ L}, HoleLegal (A c.val) n)
    {S : Finset (K × Fin (H+1))} (hproper : ProperContinuation A n S) :
    UnfillableHole A L n S ↔ EmbeddedBlocked (Function.Embedding.subtype _) (arithmeticBlockers A L n H) S := by
  classical
  unfold UnfillableHole EmbeddedBlocked
  constructor
  · intro h c
    obtain ⟨x,hx,hmem⟩ := (insert_hole_blocked_iff hH (partialClass_of_proper hbound hproper c.val) (hlegal c)).mp (h c)
    have hxb : x ≤ H := hx.2.1
    let y : Fin (H+1) := ⟨x, by omega⟩
    refine ⟨y, ?_, ?_⟩
    · simpa [arithmeticBlockers, y] using hx
    · rcases hmem with hold | ⟨z,hz,heq⟩
      · have := hbound c.val (n+x) hold
        omega
      · have : z.val = x := by omega
        have : z = y := Fin.ext this
        simpa [this] using hz
  · intro h c
    obtain ⟨x,hx,hmem⟩ := h c
    have hblock : BlockerOffset (A c.val) n H x.val := by simpa [arithmeticBlockers] using hx
    apply (insert_hole_blocked_iff hH (partialClass_of_proper hbound hproper c.val) (hlegal c)).mpr
    exact ⟨x.val, hblock, Or.inr ⟨x,hmem,rfl⟩⟩

omit [Fintype K] in
/-- Arbitrary blockers for the legal colors yield a proper partial continuation. -/
theorem realize_arithmetic_selections {A : K → Set ℕ} {L : Finset K} {n H : ℕ}
    (hH : H < n) (hfree : ∀ c, SumFree (A c))
    (hbound : ∀ c x, x ∈ A c → 0 < x ∧ x < n)
    (hdisj : ∀ c d, c ≠ d → Disjoint (A c) (A d))
    (f : {k // k ∈ L} → Fin (H+1))
    (hf : ∀ c, f c ∈ arithmeticBlockers A L n H c) :
    ProperContinuation A n (embeddedSelection (Function.Embedding.subtype _) f) := by
  classical
  let T : K → Set ℕ := fun k => {x | ∃ c : {k // k ∈ L}, c.val = k ∧ (f c).val = x}
  have hT : ∀ k x, x ∈ T k → BlockerOffset (A k) n H x := by
    intro k x hx
    rcases hx with ⟨c,hk,hx⟩
    rw [← hk, ← hx]
    simpa [arithmeticBlockers] using hf c
  have hreal := realize_offsets_joint hH hfree hbound hdisj hT
  have heq : ∀ c, resultingClass A n (embeddedSelection (Function.Embedding.subtype _) f) c =
      A c ∪ {z | ∃ x ∈ T c, z = n+x} := by
    intro c
    ext z
    simp only [resultingClass, Set.mem_union, Set.mem_ofPred_eq, T,
      embeddedSelection, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨x,⟨d,hd,hx⟩,hz⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x.val, ⟨d, hd, congrArg Fin.val hx⟩, hz⟩
    · rintro (h | ⟨x,⟨d,hd,hx⟩,hz⟩)
      · exact Or.inl h
      · refine Or.inr ⟨f d, ⟨d, hd, rfl⟩, ?_⟩
        simpa [hx] using hz
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [embeddedSelection, Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨c,rfl⟩ := hp
    have hb : BlockerOffset (A c.val) n H (f c).val := by simpa [arithmeticBlockers] using hf c
    exact (hbound c.val _ hb.1).1
  · intro c
    rw [heq]
    exact hreal.1 c
  · intro c d hcd
    rw [heq, heq]
    exact hreal.2 c d hcd

end ClassicalSchur.SingleHoleProduct

namespace ClassicalSchur.SingleHoleProduct

open SingleHole
open scoped BigOperators
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- No color can be used at the blank hole. -/
def AllColorsBlocked (A : K → Set ℕ) (n : ℕ) {H : ℕ}
    (S : Finset (K × Fin (H+1))) : Prop :=
  ∀ c, ¬ SumFree (insert n (resultingClass A n S c))

/-- Proper partial continuations which minimally leave the hole unfillable. -/
def MinimalHoleObstruction (A : K → Set ℕ) (n : ℕ) {H : ℕ}
    (S : Finset (K × Fin (H+1))) : Prop :=
  ProperContinuation A n S ∧ AllColorsBlocked A n S ∧
    ∀ T, T ⊂ S → ¬ (ProperContinuation A n T ∧ AllColorsBlocked A n T)

omit [Fintype K] in
theorem allColorsBlocked_iff_unfillable {A : K → Set ℕ} {L : Finset K} {n H : ℕ}
    (hcomplete : ∀ c, HoleLegal (A c) n → c ∈ L)
    (S : Finset (K × Fin (H+1))) :
    AllColorsBlocked A n S ↔ UnfillableHole A L n S := by
  classical
  constructor
  · intro h c
    exact h c.val
  · intro h c
    by_cases hc : c ∈ L
    · exact h ⟨c,hc⟩
    · have hnlegal : ¬ HoleLegal (A c) n := fun hn => hc (hcomplete c hn)
      unfold HoleLegal at hnlegal
      push Not at hnlegal
      obtain ⟨a, ha, b, hb, hs⟩ := hnlegal
      intro hsumfree
      apply hsumfree a (Set.mem_insert_of_mem _ (Or.inl ha)) b (Set.mem_insert_of_mem _ (Or.inl hb))
      rw [hs]
      exact Set.mem_insert _ _

/-- Full single-hole product count for arbitrary proper partial assignments.
`L` is exactly the set of colors initially legal at the hole. -/
theorem card_minimalHoleObstructions
    (A : K → Set ℕ) (L : Finset K) (n H : ℕ)
    (hH : H < n) (hfree : ∀ c, SumFree (A c))
    (hbound : ∀ c x, x ∈ A c → 0 < x ∧ x < n)
    (hdisj : ∀ c d, c ≠ d → Disjoint (A c) (A d))
    (hlegal : ∀ c : {k // k ∈ L}, HoleLegal (A c.val) n)
    (hcomplete : ∀ c, HoleLegal (A c) n → c ∈ L) :
    (by classical exact (Finset.univ.filter (MinimalHoleObstruction A n (H := H))).card) =
      ∏ c : {k // k ∈ L}, (arithmeticBlockers A L n H c).card := by
  classical
  let e : {k // k ∈ L} ↪ K := Function.Embedding.subtype _
  let B := arithmeticBlockers A L n H
  let P := fun S : Finset (K × Fin (H+1)) => ProperContinuation A n S
  have hreal : ∀ f : {k // k ∈ L} → Fin (H+1),
      (∀ c, f c ∈ B c) → P (embeddedSelection e f) :=
    fun f hf => realize_arithmetic_selections hH hfree hbound hdisj f hf
  have heq : Finset.univ.filter (MinimalHoleObstruction A n (H := H)) =
      Finset.univ.filter (EmbeddedMinimalObstruction e B P) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold MinimalHoleObstruction EmbeddedMinimalObstruction
    constructor
    · rintro ⟨hp,hb,hm⟩
      refine ⟨hp, ?_, ?_⟩
      · apply (unfillable_iff_embeddedBlocked hH hbound hlegal hp).mp
        exact (allColorsBlocked_iff_unfillable hcomplete S).mp hb
      · intro T ht ⟨hpt,hbt⟩
        apply hm T ht
        refine ⟨hpt, ?_⟩
        apply (allColorsBlocked_iff_unfillable hcomplete T).mpr
        exact (unfillable_iff_embeddedBlocked hH hbound hlegal hpt).mpr hbt
    · rintro ⟨hp,hb,hm⟩
      refine ⟨hp, ?_, ?_⟩
      · apply (allColorsBlocked_iff_unfillable hcomplete S).mpr
        exact (unfillable_iff_embeddedBlocked hH hbound hlegal hp).mpr hb
      · intro T ht ⟨hpt,hbt⟩
        apply hm T ht
        refine ⟨hpt, ?_⟩
        apply (unfillable_iff_embeddedBlocked hH hbound hlegal hpt).mp
        exact (allColorsBlocked_iff_unfillable hcomplete T).mp hbt
  rw [heq]
  exact card_embeddedMinimalObstructions e B P hreal

end ClassicalSchur.SingleHoleProduct
