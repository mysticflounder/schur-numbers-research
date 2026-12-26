/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.LockedCore

/-!
# Safe orders for Schur recolouring

The common representative and component arguments of the 2026-12-26 S(6)
start-policy audit, `family/components.md`. Ranks order the unpinned sites.
Only their relative order matters. Triple supports are finsets so a doubling
has two sites. All distances and edits ignore function values outside [1,N].
-/

namespace ClassicalSchur.LockedCore

open Finset

variable {n N : ℕ} {P : Finset ℕ} {w h f g : ℕ → Fin n} {rank : ℕ → ℕ}

/-- Direct pin list, before any propagation. -/
def Listed (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) (i : ℕ) (c : Fin n) : Prop :=
  (i ∈ P → c = w i) ∧ (i ∉ P → ¬ Blocks N P w i c)

/-- A labelled proper completion. -/
def Completion (N : ℕ) (P : Finset ℕ) (w f : ℕ → Fin n) : Prop :=
  SchurColoring N f ∧ ∀ i ∈ P, f i = w i

theorem Completion.listed (hf : Completion N P w f) (i : ℕ) : Listed N P w i (f i) := by
  refine ⟨hf.2 i, fun _ hb => ?_⟩
  obtain ⟨j, hj, _⟩ := hb.other_edit hf.1
  obtain ⟨hp, hne⟩ := mem_filter.mp hj
  exact hne (hf.2 j hp)

/-- Sites with at least two direct choices. -/
noncomputable def flexible (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun i =>
    ∃ c d, Listed N P w i c ∧ Listed N P w i d ∧ c ≠ d

theorem Completion.edits_subset_flexible (hf : Completion N P w f)
    (hg : Completion N P w g) : edits (Icc 1 N) f g ⊆ flexible N P w := by
  classical
  intro i hi
  obtain ⟨hiN, hne⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hiN, _, _, hg.listed i, hf.listed i, hne⟩

/-- A certificate specifies a hub `h` and ranks without ties on free sites.
For each triple meeting a free site, its first free site has a hub colour
excluded by the list of another site of the triple. -/
structure SafeOrder (N : ℕ) (P : Finset ℕ) (w h : ℕ → Fin n) (rank : ℕ → ℕ) : Prop where
  subset : P ⊆ Icc 1 N
  proper : ProperPins N P w
  choice : ∀ i ∈ Icc 1 N, Listed N P w i (h i)
  inj : ∀ i ∈ Icc 1 N, i ∉ P → ∀ j ∈ Icc 1 N, j ∉ P → rank i = rank j → i = j
  safe : ∀ x y : ℕ, 0 < x → 0 < y → x + y ≤ N →
    let T : Finset ℕ := {x, y, x + y}
    (∃ i ∈ T, i ∉ P) →
      ∃ i ∈ T, i ∉ P ∧ (∀ j ∈ T, j ∉ P → rank i ≤ rank j) ∧
        ∃ j ∈ T, j ≠ i ∧ ¬ Listed N P w j (h i)

/-- A walk in the labelled graph with exactly `d` edits. A link with
identical values on the interval costs zero and represents no edit. -/
inductive EditPath (N : ℕ) : (ℕ → Fin n) → (ℕ → Fin n) → ℕ → Prop where
  | link {f g : ℕ → Fin n} (hf : SchurColoring N f) (hg : SchurColoring N g)
      (hle : (edits (Icc 1 N) f g).card ≤ 1) :
      EditPath N f g (edits (Icc 1 N) f g).card
  | trans {f g u : ℕ → Fin n} {a b : ℕ} : EditPath N f g a → EditPath N g u b → EditPath N f u (a + b)

namespace EditPath

variable {d : ℕ}

theorem symm (p : EditPath N f g d) : EditPath N g f d := by
  induction p with
  | @link f g hf hg hle =>
    have heq : edits (Icc 1 N) f g = edits (Icc 1 N) g f := by
      ext i
      simp [edits, ne_comm]
    rw [heq] at hle ⊢
    exact .link hg hf hle
  | trans _ _ ih₁ ih₂ => rw [Nat.add_comm]; exact ih₂.trans ih₁

/-- Every labelled walk costs at least the Hamming distance. -/
theorem lower_bound (p : EditPath N f g d) : (edits (Icc 1 N) f g).card ≤ d := by
  induction p with
  | link => exact le_rfl
  | @trans f g u a b _ _ ih₁ ih₂ =>
    have hs : edits (Icc 1 N) f u ⊆ edits (Icc 1 N) f g ∪ edits (Icc 1 N) g u := by
      intro i hi
      simp only [edits, mem_filter, mem_union] at hi ⊢
      grind
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ih₁ ih₂))

theorem preserves (p : EditPath N f g d) (hp : P ⊆ Icc 1 N) (hl : Locked N P w)
    (hf : Completion N P w f) : Completion N P w g := by
  induction p with
  | @link f g _ hg hle =>
    refine ⟨hg, hl.agree_of_card_edits_le_one hg ((card_le_card ?_).trans hle)⟩
    intro i hi
    obtain ⟨hiP, hne⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hp hiP, by rw [hf.2 i hiP]; exact hne⟩
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hf)

theorem renamed (p : EditPath N f g d) :
    Relation.ReflTransGen (RenamedMove N 1) f g := by
  induction p with
  | link _ hg hle => exact .single ⟨hg, Equiv.refl _, hle⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end EditPath

namespace SafeOrder

variable (s : SafeOrder N P w h rank)
include s

private theorem pins : ∀ i ∈ P, h i = w i :=
  fun i hi => (s.choice i (s.subset hi)).1 hi

omit s in
private theorem in_range {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ N)
    {i : ℕ} (hi : i ∈ ({x, y, x + y} : Finset ℕ)) : i ∈ Icc 1 N := by
  simp only [mem_insert, mem_singleton] at hi
  rw [mem_Icc]
  omega

/-- The certificate gives a proper completion even if none is supplied. -/
theorem hub : Completion N P w h := by
  refine ⟨?_, s.pins⟩
  intro x y hx hy hxy he hc
  let T : Finset ℕ := {x, y, x + y}
  have mono (i) (hi : i ∈ T) : h i = h x := by
    simp only [T, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> grind
  by_cases hfree : ∃ i ∈ T, i ∉ P
  · obtain ⟨i, hi, _, _, j, hj, _, hbad⟩ := s.safe x y hx hy hxy hfree
    exact hbad ((mono j hj).trans (mono i hi).symm ▸ s.choice j (in_range hx hy hxy hj))
  · push Not at hfree
    have h₁ := hfree x (by simp [T])
    have h₂ := hfree y (by simp [T])
    have h₃ := hfree (x + y) (by simp [T])
    rw [s.pins x h₁, s.pins y h₂] at he
    rw [s.pins (x + y) h₃, s.pins x h₁] at hc
    exact s.proper x y hx hy hxy h₁ h₂ h₃ he hc

omit s in
/-- Set all sites of rank below `k` to the hub. -/
def project (h : ℕ → Fin n) (rank : ℕ → ℕ) (k : ℕ) (f : ℕ → Fin n) (i : ℕ) : Fin n :=
  if rank i < k then h i else f i

/-- Projection along any initial segment preserves proper completions. -/
theorem project_completion (hf : Completion N P w f) (k : ℕ) :
    Completion N P w (project h rank k f) := by
  refine ⟨?_, fun i hi => by simp [project, s.pins i hi, hf.2 i hi]⟩
  intro x y hx hy hxy he hc
  let T : Finset ℕ := {x, y, x + y}
  have mono (i) (hi : i ∈ T) : project h rank k f i = project h rank k f x := by
    simp only [T, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> grind
  by_cases hp : ∃ a ∈ T, a ∉ P ∧ rank a < k
  · obtain ⟨a, ha, hfree, ha'⟩ := hp
    obtain ⟨i, hi, _, hmin, j, hj, _, hbad⟩ := s.safe x y hx hy hxy ⟨a, ha, hfree⟩
    have hjl : Listed N P w j (project h rank k f j) := by
      unfold project
      split
      · exact s.choice j (in_range hx hy hxy hj)
      · exact hf.listed j
    rw [(mono j hj).trans (mono i hi).symm, project, ite_eq_left ((hmin a ha hfree).trans_lt ha')] at hjl
    exact hbad hjl
  · have keep (a) (ha : a ∈ T) : project h rank k f a = f a := by
      unfold project
      split
      next hr =>
        have haP : a ∈ P := Classical.byContradiction fun hn => hp ⟨a, ha, hn, hr⟩
        exact (s.pins a haP).trans (hf.2 a haP).symm
      · rfl
    rw [keep x (by simp [T]), keep y (by simp [T])] at he
    rw [keep (x + y) (by simp [T]), keep x (by simp [T])] at hc
    exact hf.1 x y hx hy hxy he hc

omit s in
/-- A common projection cannot create a disagreement. -/
theorem project_edits_subset (h : ℕ → Fin n) (rank : ℕ → ℕ) (k : ℕ) (f g : ℕ → Fin n) :
    edits (Icc 1 N) (project h rank k f) (project h rank k g) ⊆ edits (Icc 1 N) f g := by
  intro i hi
  obtain ⟨hiN, hne⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hiN, fun he => hne (by simp [project, he])⟩

/-- Process one rank at a time. The changes at successive ranks are disjoint. -/
theorem project_path (hf : Completion N P w f) (k : ℕ) :
    EditPath N f (project h rank k f) (edits (Icc 1 N) f (project h rank k f)).card := by
  induction k with
  | zero =>
    refine .link hf.1 (s.project_completion hf 0).1 ?_
    simp [edits, project]
  | succ k ih =>
    let a := project h rank k f
    let b := project h rank (k + 1) f
    have changed (i) (hi : i ∈ edits (Icc 1 N) a b) :
        i ∈ Icc 1 N ∧ i ∉ P ∧ rank i = k := by
      obtain ⟨hiN, hne⟩ := mem_filter.mp hi
      refine ⟨hiN, ?_, ?_⟩
      · intro hiP
        exact hne (by simp [a, b, project, hf.2 i hiP, s.pins i hiP])
      · simp only [a, b, project] at hne
        split_ifs at hne <;> first | contradiction | omega
    have step : (edits (Icc 1 N) a b).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨hiN, hiP, hi'⟩ := changed i hi
      obtain ⟨hjN, hjP, hj'⟩ := changed j hj
      exact s.inj i hiN hiP j hjN hjP (hi'.trans hj'.symm)
    have hd : Disjoint (edits (Icc 1 N) f a) (edits (Icc 1 N) a b) := by
      refine disjoint_left.mpr fun i hi hj => ?_
      exact (mem_filter.mp hi).2 (by simp [a, project, (changed i hj).2.2])
    have hu : edits (Icc 1 N) f b = edits (Icc 1 N) f a ∪ edits (Icc 1 N) a b := by
      ext i
      simp only [edits, mem_filter, mem_union, a, b, project]
      split_ifs <;> grind
    change EditPath N f b (edits (Icc 1 N) f b).card
    rw [hu, card_union_of_disjoint hd]
    exact ih.trans (.link (s.project_completion hf k).1 (s.project_completion hf (k + 1)).1 step)

/-- The labelled path to the hub is shortest by `EditPath.lower_bound`. -/
theorem path_to_hub (hf : Completion N P w f) :
    EditPath N f h (edits (Icc 1 N) f h).card := by
  let k := (Icc 1 N).sup rank + 1
  have he (i) (hi : i ∈ Icc 1 N) : project h rank k f i = h i := by
    have hlt : rank i < k := Nat.lt_succ_of_le (le_sup (f := rank) hi)
    simp [project, hlt]
  have hzero : edits (Icc 1 N) (project h rank k f) h = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hiN, hne⟩ := mem_filter.mp hi
    exact hne (he i hiN).symm
  have heq : edits (Icc 1 N) f (project h rank k f) = edits (Icc 1 N) f h := by
    ext i
    simp only [edits, mem_filter]
    exact and_congr_right fun hi => by rw [he i hi]
  have p := (s.project_path hf k).trans
    (.link (s.project_completion hf k).1 s.hub.1 (by simp [hzero]))
  simpa only [heq, hzero, card_empty, Nat.add_zero] using p

/-- Every labelled completion belongs to the component of the hub, and
lockedness rules out all exits from this family. -/
theorem component (hl : Locked N P w) (f : ℕ → Fin n) :
    Completion N P w f ↔ ∃ d, EditPath N h f d := by
  constructor
  · intro hf
    exact ⟨_, (s.path_to_hub hf).symm⟩
  · rintro ⟨d, p⟩
    exact p.preserves s.subset hl s.hub

/-- Allowing global colour permutations at each step gives the component
of the partition represented by the hub. -/
theorem renamed_component (hl : Locked N P w) (f : ℕ → Fin n) :
    SchurColoring N f ∧ RenamedCompletion P w f ↔
      Relation.ReflTransGen (RenamedMove N 1) h f := by
  constructor
  · rintro ⟨hf, σ, hσ⟩
    have p := (s.path_to_hub (f := σ ∘ f) ⟨hf.comp_perm σ, hσ⟩).symm.renamed
    exact p.tail ⟨hf, σ, by simp [edits]⟩
  · intro p
    refine ⟨?_, hl.radiusBound_one.renamedPath s.subset ⟨Equiv.refl _, s.pins⟩ p⟩
    have hh := s.hub.1
    clear s
    induction p with
    | refl => exact hh
    | tail _ hm _ => exact hm.1

/-- Stop before the last site with a choice, then join the projected
words directly. Natural subtraction makes the bound zero for a rigid list. -/
theorem diameter (hf : Completion N P w f) (hg : Completion N P w g) :
    ∃ d ≤ 2 * (flexible N P w).card - 1, EditPath N f g d := by
  classical
  let F := flexible N P w
  by_cases hF : F.Nonempty
  · obtain ⟨a, ha, hmax⟩ := F.exists_max_image rank hF
    let k := rank a
    have info (i) (hi : i ∈ F) : i ∈ Icc 1 N ∧ i ∉ P := by
      obtain ⟨hiN, c, d, hc, hd, hne⟩ := mem_filter.mp hi
      exact ⟨hiN, fun hp => hne ((hc.1 hp).trans (hd.1 hp).symm)⟩
    have cost {u : ℕ → Fin n} (hu : Completion N P w u) :
        (edits (Icc 1 N) u (project h rank k u)).card ≤ F.card - 1 := by
      rw [← card_erase_of_mem ha]
      apply card_le_card
      intro i hi
      refine mem_erase.mpr ⟨?_, hu.edits_subset_flexible (s.project_completion hu k) hi⟩
      rintro rfl
      exact (mem_filter.mp hi).2 (by simp [project, k])
    have bridge : (edits (Icc 1 N) (project h rank k f) (project h rank k g)).card ≤ 1 := by
      apply card_le_one_iff_subset_singleton.mpr
      refine ⟨a, fun i hi => mem_singleton.mpr ?_⟩
      have hiF : i ∈ F := hf.edits_subset_flexible hg (project_edits_subset h rank k f g hi)
      have hge : ¬rank i < k := fun hlt => (mem_filter.mp hi).2 (by simp [project, hlt])
      exact s.inj i (info i hiF).1 (info i hiF).2 a (info a ha).1 (info a ha).2
        (le_antisymm (hmax i hiF) (le_of_not_gt hge))
    have p := (s.project_path hf k).trans (.link (s.project_completion hf k).1
      (s.project_completion hg k).1 bridge)
    refine ⟨_, ?_, p.trans (s.project_path hg k).symm⟩
    change _ ≤ 2 * F.card - 1
    have cf := cost hf
    have cg := cost hg
    have hm : 0 < F.card := card_pos.mpr hF
    omega
  · have hz : (edits (Icc 1 N) f g).card = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_of_forall_notMem fun i hi => hF ⟨i, hf.edits_subset_flexible hg hi⟩
    exact ⟨_, by omega, .link hf.1 hg.1 (by omega)⟩

end SafeOrder
end ClassicalSchur.LockedCore
