/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Minimal witness sets for two blanks

This is the selection argument for two blanks. An assignment can block alternatives at both blanks only in
its own color. The predicates testing whether it blocks each blank are fixed.
Admissibility of a joint assignment, including interactions between assignments,
is a separate condition.
-/

namespace ClassicalSchur.TwoDemandWitnesses

open Finset

variable {C X : Type*}

/-- Every demanded color has an assignment that hits this side. -/
def Covered (L : C → Prop) (H : C → X → Prop) (T : Finset (C × X)) : Prop :=
  ∀ c, L c → ∃ x, (c, x) ∈ T ∧ H c x

/-- Both sides are covered, possibly by shared witnesses. -/
def Covers (L R : C → Prop) (H K : C → X → Prop) (T : Finset (C × X)) : Prop :=
  Covered L H T ∧ Covered R K T

/-- No proper subset of the assignments still covers both sides. -/
def MinimalCover (L R : C → Prop) (H K : C → X → Prop) (T : Finset (C × X)) : Prop :=
  Covers L R H K T ∧ ∀ S ⊆ T, Covers L R H K S → S = T

/-- Each demanded color has exactly one witness on this side. -/
def ExactlyOne (L : C → Prop) (H : C → X → Prop) (T : Finset (C × X)) : Prop :=
  ∀ c, L c → ∃! x, (c, x) ∈ T ∧ H c x

variable {L R : C → Prop} {H K : C → X → Prop} {T : Finset (C × X)}

/-- The side needs this assignment and has no replacement for it. -/
private def Essential (L : C → Prop) (H : C → X → Prop) (T : Finset (C × X))
    (c : C) (x : X) : Prop :=
  L c ∧ H c x ∧ ∀ y, (c, y) ∈ T → H c y → y = x

private theorem Covered.erase [DecidableEq C] [DecidableEq X] {c : C} {x : X}
    (h : Covered L H T) (hn : ¬ Essential L H T c x) : Covered L H (T.erase (c, x)) := by
  intro d hd
  obtain ⟨y, hy, hit⟩ := h d hd
  by_cases he : (d, y) = (c, x)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    by_contra hbad
    refine hn ⟨hd, hit, ?_⟩
    intro z hz hhit
    by_contra hne
    exact hbad ⟨z, mem_erase.mpr ⟨fun eq => hne (Prod.mk.inj eq).2, hz⟩, hhit⟩
  · exact ⟨y, mem_erase.mpr ⟨he, hy⟩, hit⟩

private theorem MinimalCover.essential (h : MinimalCover L R H K T) {c : C} {x : X}
    (hx : (c, x) ∈ T) : Essential L H T c x ∨ Essential R K T c x := by
  classical
  by_contra hno
  have he := h.2 _ (erase_subset (c, x) T)
    ⟨h.1.1.erase (fun a => hno (.inl a)), h.1.2.erase (fun a => hno (.inr a))⟩
  exact notMem_erase _ _ (he.symm ▸ hx)

private theorem MinimalCover.exactlyOne (h : MinimalCover L R H K T) :
    ExactlyOne L H T := by
  intro c hc
  obtain ⟨x, hx, hit⟩ := h.1.1 c hc
  refine ⟨x, ⟨hx, hit⟩, ?_⟩
  rintro y ⟨hy, hity⟩
  rcases h.essential hx with ax | bx
  · exact ax.2.2 y hy hity
  rcases h.essential hy with ay | by'
  · exact (ay.2.2 x hx hit).symm
  · exact bx.2.2 y hy by'.2.1

private theorem ExactlyOne.required {S : Finset (C × X)} (h : ExactlyOne L H T)
    (sub : S ⊆ T) (cov : Covered L H S) {c : C} {x : X} (hx : (c, x) ∈ T)
    (hc : L c) (hit : H c x) : (c, x) ∈ S := by
  obtain ⟨y, hy, hity⟩ := cov c hc
  have he := (h c hc).unique ⟨sub hy, hity⟩ ⟨hx, hit⟩
  exact he ▸ hy

/-- Minimality forces uniqueness even for an assignment that could also
serve the opposite side. Conversely, uniqueness makes every useful assignment
necessary. -/
theorem minimalCover_iff :
    MinimalCover L R H K T ↔ ExactlyOne L H T ∧ ExactlyOne R K T ∧
      ∀ c x, (c, x) ∈ T → (L c ∧ H c x) ∨ (R c ∧ K c x) := by
  constructor
  · intro h
    have hs : MinimalCover R L K H T := ⟨h.1.symm, fun S sub cov => h.2 S sub cov.symm⟩
    refine ⟨h.exactlyOne, hs.exactlyOne, ?_⟩
    intro c x hx
    exact (h.essential hx).imp (fun a => ⟨a.1, a.2.1⟩) (fun a => ⟨a.1, a.2.1⟩)
  · rintro ⟨hl, hr, use⟩
    refine ⟨⟨fun c hc => (hl c hc).exists, fun c hc => (hr c hc).exists⟩, ?_⟩
    intro S sub cov
    refine Subset.antisymm sub ?_
    rintro ⟨c, x⟩ hx
    rcases use c x hx with ⟨hc, hit⟩ | ⟨hc, hit⟩
    · exact hl.required sub cov.1 hx hc hit
    · exact hr.required sub cov.2 hx hc hit

/-- A single stage chooses one assignment per demand and no other assignments. -/
def Selection (L : C → Prop) (H : C → X → Prop) (A : Finset (C × X)) : Prop :=
  ExactlyOne L H A ∧ ∀ c x, (c, x) ∈ A → L c ∧ H c x

/-- Right-side demands left uncovered by the first stage. -/
def Remaining (R : C → Prop) (K : C → X → Prop) (A : Finset (C × X)) (c : C) : Prop :=
  R c ∧ ¬ ∃ x, (c, x) ∈ A ∧ K c x

/-- The second stage may only use assignments that do not also serve a left
demand. A witness shared by both sides always belongs to the first stage. -/
def LeftFirst (L R : C → Prop) (H K : C → X → Prop)
    (T A B : Finset (C × X)) : Prop :=
  (∀ c x, (c, x) ∈ T ↔ (c, x) ∈ A ∨ (c, x) ∈ B) ∧
    Selection L H A ∧ Selection (Remaining R K A) K B ∧
    ∀ c x, (c, x) ∈ B → ¬ (L c ∧ H c x)

variable {A B A' B' : Finset (C × X)}

/-- All left hits are identified in the original assignment, before extending it. -/
theorem LeftFirst.mem_left (h : LeftFirst L R H K T A B) (c : C) (x : X) :
    (c, x) ∈ A ↔ (c, x) ∈ T ∧ L c ∧ H c x := by
  constructor
  · intro ha
    exact ⟨(h.1 c x).mpr (.inl ha), h.2.1.2 c x ha⟩
  · rintro ⟨ht, hit⟩
    exact ((h.1 c x).mp ht).resolve_right (fun hb => h.2.2.2 c x hb hit)

theorem LeftFirst.mem_right (h : LeftFirst L R H K T A B) (c : C) (x : X) :
    (c, x) ∈ B ↔ (c, x) ∈ T ∧ ¬ (L c ∧ H c x) := by
  constructor
  · intro hb
    exact ⟨(h.1 c x).mpr (.inr hb), h.2.2.2 c x hb⟩
  · rintro ⟨ht, hit⟩
    exact ((h.1 c x).mp ht).resolve_left (fun ha => hit (h.2.1.2 c x ha))

/-- Different stage choices cannot lead to the same final assignment. -/
theorem LeftFirst.unique (h : LeftFirst L R H K T A B) (h' : LeftFirst L R H K T A' B') :
    A = A' ∧ B = B' := by
  constructor
  · exact Finset.ext fun ⟨c, x⟩ => (h.mem_left c x).trans (h'.mem_left c x).symm
  · exact Finset.ext fun ⟨c, x⟩ => (h.mem_right c x).trans (h'.mem_right c x).symm

/-- The staged recipe produces a minimal cover. In a color already served
on the right by stage one, all assignments of that color are in stage one. -/
theorem LeftFirst.minimalCover (h : LeftFirst L R H K T A B) :
    MinimalCover L R H K T := by
  obtain ⟨ha, useA⟩ := h.2.1
  obtain ⟨hb, useB⟩ := h.2.2.1
  refine minimalCover_iff.mpr ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, ⟨hx, hit⟩, uniq⟩ := ha c hc
    refine ⟨x, ⟨(h.1 c x).mpr (.inl hx), hit⟩, ?_⟩
    rintro y ⟨hy, hity⟩
    exact uniq y ⟨(h.mem_left c y).mpr ⟨hy, hc, hity⟩, hity⟩
  · intro c hc
    by_cases served : ∃ x, (c, x) ∈ A ∧ K c x
    · obtain ⟨x, hx, hit⟩ := served
      have hleft := useA c x hx
      refine ⟨x, ⟨(h.1 c x).mpr (.inl hx), hit⟩, ?_⟩
      rintro y ⟨hy, _⟩
      rcases (h.1 c y).mp hy with ya | yb
      · exact (ha c hleft.1).unique ⟨ya, (useA c y ya).2⟩ ⟨hx, hleft.2⟩
      · exact ((useB c y yb).1.2 ⟨x, hx, hit⟩).elim
    · obtain ⟨x, ⟨hx, hit⟩, uniq⟩ := hb c ⟨hc, served⟩
      refine ⟨x, ⟨(h.1 c x).mpr (.inr hx), hit⟩, ?_⟩
      rintro y ⟨hy, hity⟩
      exact uniq y ⟨((h.1 c y).mp hy).resolve_left (fun ya => served ⟨y, ya, hity⟩), hity⟩
  · intro c x hx
    rcases (h.1 c x).mp hx with xa | xb
    · exact .inl (useA c x xa)
    · exact .inr ⟨(useB c x xb).1.1, (useB c x xb).2⟩

/-- Every minimal cover can be reconstructed in two stages. -/
theorem minimalCover_iff_leftFirst :
    MinimalCover L R H K T ↔ ∃ A B, LeftFirst L R H K T A B := by
  classical
  refine ⟨?_, fun ⟨_, _, h⟩ => h.minimalCover⟩
  intro h
  obtain ⟨hl, hr, use⟩ := minimalCover_iff.mp h
  let p : C × X → Prop := fun a => L a.1 ∧ H a.1 a.2
  let A := T.filter p
  let B := T.filter (fun a => ¬ p a)
  have ma (c : C) (x : X) : (c, x) ∈ A ↔ (c, x) ∈ T ∧ L c ∧ H c x := mem_filter
  have mb (c : C) (x : X) : (c, x) ∈ B ↔ (c, x) ∈ T ∧ ¬ (L c ∧ H c x) := mem_filter
  refine ⟨A, B, ?_, ⟨?_, fun c x hx => ((ma c x).mp hx).2⟩,
    ⟨?_, ?_⟩, fun c x hx => ((mb c x).mp hx).2⟩
  · intro c x
    rw [ma, mb, ← and_or_left, and_iff_left (Classical.em _)]
  · intro c hc
    obtain ⟨x, ⟨hx, hit⟩, uniq⟩ := hl c hc
    refine ⟨x, ⟨(ma c x).mpr ⟨hx, hc, hit⟩, hit⟩, ?_⟩
    rintro y ⟨hy, hity⟩
    exact uniq y ⟨((ma c y).mp hy).1, hity⟩
  · rintro c ⟨hc, missing⟩
    obtain ⟨x, ⟨hx, hit⟩, uniq⟩ := hr c hc
    have hno : ¬ (L c ∧ H c x) := fun a => missing ⟨x, (ma c x).mpr ⟨hx, a⟩, hit⟩
    refine ⟨x, ⟨(mb c x).mpr ⟨hx, hno⟩, hit⟩, ?_⟩
    rintro y ⟨hy, hity⟩
    exact uniq y ⟨((mb c y).mp hy).1, hity⟩
  · intro c x xb
    obtain ⟨hx, hno⟩ := (mb c x).mp xb
    obtain ⟨hc, hit⟩ := (use c x hx).resolve_left hno
    refine ⟨⟨hc, ?_⟩, hit⟩
    rintro ⟨y, ya, hity⟩
    obtain ⟨hy, left⟩ := (ma c y).mp ya
    have he := (hr c hc).unique ⟨hy, hity⟩ ⟨hx, hit⟩
    exact hno (he ▸ left)

section Count

open scoped Classical

variable [Fintype C] [DecidableEq C] [DecidableEq X]

private noncomputable def choices {D : C → Prop} (f : {c // D c} → X) :
    Finset (C × X) :=
  univ.image fun c => (c.val, f c)

private theorem mem_choices {D : C → Prop} {f : {c // D c} → X} {c : C} {x : X} :
    (c, x) ∈ choices f ↔ ∃ h : D c, f ⟨c, h⟩ = x := by
  constructor
  · intro hx
    obtain ⟨⟨d, hd⟩, _, he⟩ := mem_image.mp hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hd, rfl⟩
  · rintro ⟨hc, rfl⟩
    exact mem_image.mpr ⟨⟨c, hc⟩, mem_univ _, rfl⟩

private theorem choices_injective {D : C → Prop} {f g : {c // D c} → X}
    (h : choices f = choices g) : f = g := by
  funext c
  have hm : (c.val, f c) ∈ choices f := mem_choices.mpr ⟨c.property, rfl⟩
  rw [h] at hm
  obtain ⟨_, eq⟩ := mem_choices.mp hm
  exact eq.symm

private theorem choices_realize {f : {c // Remaining R K A c} → X} (ha : Selection L H A)
    (hf : ∀ c, K c.val (f c) ∧ ¬ (L c.val ∧ H c.val (f c))) :
    LeftFirst L R H K (A ∪ choices f) A (choices f) := by
  refine ⟨fun _ _ => mem_union, ha, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    refine ⟨f ⟨c, hc⟩, ⟨mem_choices.mpr ⟨hc, rfl⟩, (hf ⟨c, hc⟩).1⟩, ?_⟩
    rintro y ⟨hy, _⟩
    obtain ⟨_, eq⟩ := mem_choices.mp hy
    exact eq.symm
  · intro c x hx
    obtain ⟨hc, rfl⟩ := mem_choices.mp hx
    exact ⟨hc, (hf ⟨c, hc⟩).1⟩
  · intro c x hx
    obtain ⟨hc, rfl⟩ := mem_choices.mp hx
    exact (hf ⟨c, hc⟩).2

/-- Sum over the distinct first stages and multiply the admissible lists
for the still-uncovered colors. The membership hypothesis specifies exactly
which staged choices satisfy any additional constraints of the application. -/
theorem card_leftFirst (left answers : Finset (Finset (C × X)))
    (right : (A : Finset (C × X)) → {c // Remaining R K A c} → Finset X)
    (first : ∀ A ∈ left, Selection L H A)
    (second : ∀ A ∈ left, ∀ c, ∀ x ∈ right A c, K c.val x ∧ ¬ (L c.val ∧ H c.val x))
    (spec : ∀ T, T ∈ answers ↔ ∃ A B, LeftFirst L R H K T A B ∧ A ∈ left ∧
      ∀ c : {c // Remaining R K A c}, ∀ x, (c.val, x) ∈ B → x ∈ right A c) :
    answers.card = ∑ A ∈ left, ∏ c, (right A c).card := by
  let pairs := left.sigma fun A => Fintype.piFinset (right A)
  have pair_mem (A : Finset (C × X)) (f : {c // Remaining R K A c} → X) :
      ⟨A, f⟩ ∈ pairs ↔ A ∈ left ∧ ∀ c, f c ∈ right A c := by
    simp only [pairs, mem_sigma, Fintype.mem_piFinset]
  have staged (A : Finset (C × X)) (f : {c // Remaining R K A c} → X)
      (h : ⟨A, f⟩ ∈ pairs) : LeftFirst L R H K (A ∪ choices f) A (choices f) := by
    obtain ⟨ha, hf⟩ := (pair_mem A f).mp h
    exact choices_realize (first A ha) (fun c => second A ha c _ (hf c))
  suffices pairs.card = answers.card by
    rw [← this]
    simp only [pairs, card_sigma, Fintype.card_piFinset]
  refine card_bij (fun p _ => p.1 ∪ choices p.2) ?_ ?_ ?_
  · rintro ⟨A, f⟩ h
    obtain ⟨ha, hf⟩ := (pair_mem A f).mp h
    refine (spec _).mpr ⟨A, choices f, staged A f h, ha, ?_⟩
    intro c x hx
    obtain ⟨_, rfl⟩ := mem_choices.mp hx
    exact hf c
  · rintro ⟨A, f⟩ ha ⟨D, g⟩ hd he
    change A ∪ choices f = D ∪ choices g at he
    have ht := staged A f ha
    rw [he] at ht
    obtain ⟨rfl, heq⟩ := ht.unique (staged D g hd)
    rw [choices_injective heq]
  · intro T ht
    obtain ⟨A, B, h, ha, legal⟩ := (spec T).mp ht
    have pick (c : {c // Remaining R K A c}) : ∃ x, (c.val, x) ∈ B ∧ K c.val x :=
      (h.2.2.1.1 c.val c.property).exists
    choose f hf using pick
    refine ⟨⟨A, f⟩, (pair_mem A f).mpr ⟨ha, fun c => legal c _ (hf c).1⟩, ?_⟩
    change A ∪ choices f = T
    refine Finset.ext fun ⟨c, x⟩ => ?_
    rw [mem_union, h.1, mem_choices]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨hc, rfl⟩
      exact (hf ⟨c, hc⟩).1
    · intro hx
      obtain ⟨hc, hit⟩ := h.2.2.1.2 c x hx
      exact ⟨hc, (h.2.2.1.1 c hc).unique (hf ⟨c, hc⟩) ⟨hx, hit⟩⟩

/-- Count all admissible minimal covers when the extra admissibility test
`P` factors over the lists at the second stage. It suffices to check this
factorization on staged assignments. -/
theorem card_minimalCover_filter [Fintype X] (P : Finset (C × X) → Prop)
    (left : Finset (Finset (C × X)))
    (right : (A : Finset (C × X)) → {c // Remaining R K A c} → Finset X)
    (first : ∀ A ∈ left, Selection L H A)
    (second : ∀ A ∈ left, ∀ c, ∀ x ∈ right A c, K c.val x ∧ ¬ (L c.val ∧ H c.val x))
    (spec : ∀ T A B, LeftFirst L R H K T A B → (P T ↔ A ∈ left ∧
      ∀ c : {c // Remaining R K A c}, ∀ x, (c.val, x) ∈ B → x ∈ right A c)) :
    (univ.filter fun T => MinimalCover L R H K T ∧ P T).card =
      ∑ A ∈ left, ∏ c, (right A c).card := by
  apply card_leftFirst left _ right first second
  intro T
  rw [mem_filter, and_iff_right (mem_univ T)]
  constructor
  · rintro ⟨hm, hp⟩
    obtain ⟨A, B, h⟩ := minimalCover_iff_leftFirst.mp hm
    exact ⟨A, B, h, (spec T A B h).mp hp⟩
  · rintro ⟨A, B, h, lists⟩
    exact ⟨h.minimalCover, (spec T A B h).mpr lists⟩

end Count

end ClassicalSchur.TwoDemandWitnesses
