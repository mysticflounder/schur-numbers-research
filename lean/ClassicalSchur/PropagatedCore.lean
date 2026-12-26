/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.LockedCore

/-!
# Resisting pins under singleton propagation

Source: the 2026-12-26 S(6) start-policy audit, `family/propagation.md`,
“A test on a fixed domain” and “Why different masks separate components”.

An edge is a forbidden monochromatic finset. The domain is implicit in the
edges and initial support. Sites outside both have no effect. In particular,
erasing a pin leaves *all* incident edges available for future probes.
The support and labels use the same representation as `LockedCore`.
-/

namespace ClassicalSchur.PropagatedCore

variable {n : ℕ} {E F : Finset ℕ → Prop} {P Q S : Finset ℕ}
  {w f : ℕ → Fin n} {i : ℕ} {c : Fin n}

/-- No edge is monochromatic. -/
def Proper (E : Finset ℕ → Prop) (w : ℕ → Fin n) : Prop :=
  ∀ T, E T → ∀ c, (∀ j ∈ T, w j = c) → False

/-- Least closure of list deletions. A singleton premise rules out every
other colour. An already empty premise also satisfies it, in which case a
contradiction has already been obtained. -/
inductive Excluded (E : Finset ℕ → Prop) (P : Finset ℕ) (w : ℕ → Fin n) :
    ℕ → Fin n → Prop
  | pin {i : ℕ} {c : Fin n} : i ∈ P → c ≠ w i → Excluded E P w i c
  | edge {T : Finset ℕ} {i : ℕ} {c : Fin n} : E T → i ∈ T →
      (∀ j ∈ T, j ≠ i → ∀ d, d ≠ c → Excluded E P w j d) → Excluded E P w i c

/-- At least one list is empty. -/
def Conflict (E : Finset ℕ → Prop) (P : Finset ℕ) (w : ℕ → Fin n) : Prop :=
  ∃ i, ∀ c, Excluded E P w i c

/-- Every deletion preserves the colour of any proper completion. -/
theorem Excluded.sound (h : Excluded E P w i c) (hf : Proper E f)
    (ha : ∀ j ∈ P, f j = w j) : f i ≠ c := by
  induction h with
  | pin hi hne => exact fun he => hne (he.symm.trans (ha _ hi))
  | @edge T i c hT hi _ ih =>
    intro he
    apply hf T hT c
    intro j hj
    by_cases hji : j = i
    · exact hji.symm ▸ he
    · by_contra hne
      exact ih j hj hji (f j) hne rfl

theorem Conflict.no_completion (h : Conflict E P w) (hf : Proper E f)
    (ha : ∀ j ∈ P, f j = w j) : False := by
  obtain ⟨i, hi⟩ := h
  exact (hi (f i)).sound hf ha rfl

/-- Replay a derivation under more constraints and pins, allowing a
simultaneous bijective change of colour names. -/
theorem Excluded.map (h : Excluded E P w i c) (hEF : ∀ T, E T → F T)
    (hPQ : P ⊆ Q) (σ : Equiv.Perm (Fin n)) (ha : ∀ j ∈ P, f j = σ (w j)) :
    Excluded F Q f i (σ c) := by
  induction h with
  | pin hi hne => exact .pin (hPQ hi) (by rw [ha _ hi]; exact σ.injective.ne hne)
  | @edge T i c hT hi _ ih =>
    apply Excluded.edge (hEF _ hT) hi
    intro j hj hji d hd
    obtain ⟨b, rfl⟩ := σ.surjective d
    exact ih j hj hji b (fun he => hd (congrArg σ he))

theorem Conflict.map (h : Conflict E P w) (hEF : ∀ T, E T → F T)
    (hPQ : P ⊆ Q) (σ : Equiv.Perm (Fin n)) (ha : ∀ j ∈ P, f j = σ (w j)) :
    Conflict F Q f := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun d => ?_⟩
  obtain ⟨b, rfl⟩ := σ.surjective d
  exact (hi b).map hEF hPQ σ ha

theorem Conflict.mono (h : Conflict E P w) (hEF : ∀ T, E T → F T)
    (hPQ : P ⊆ Q) (ha : ∀ j ∈ P, f j = w j) : Conflict F Q f :=
  h.map hEF hPQ (Equiv.refl _) ha

/-- Replace the label at `i`, pin it even if it was a hole, and start fresh. -/
def ProbeFails (E : Finset ℕ → Prop) (P : Finset ℕ) (w : ℕ → Fin n)
    (i : ℕ) (c : Fin n) : Prop :=
  Conflict E (insert i P) (Function.update w i c)

theorem ProbeFails.no_completion (h : ProbeFails E P w i c) (hf : Proper E f)
    (hi : f i = c) (ha : ∀ j ∈ P, j ≠ i → f j = w j) : False := by
  apply Conflict.no_completion h hf
  intro j hj
  by_cases he : j = i
  · subst j
    simpa using hi
  · rw [Function.update_of_ne he]
    exact ha j ((Finset.mem_insert.mp hj).resolve_left he) he

theorem ProbeFails.map (h : ProbeFails E P w i c) (hEF : ∀ T, E T → F T)
    (hPQ : P ⊆ Q) (σ : Equiv.Perm (Fin n)) (ha : ∀ j ∈ P, f j = σ (w j)) :
    ProbeFails F Q f i (σ c) := by
  apply Conflict.map h hEF (Finset.insert_subset_insert i hPQ) σ
  intro j hj
  by_cases he : j = i
  · subst j
    simp
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact ha j ((Finset.mem_insert.mp hj).resolve_left he)

def ResistsAt (E : Finset ℕ → Prop) (P : Finset ℕ) (w : ℕ → Fin n) (i : ℕ) : Prop :=
  ∀ c, c ≠ w i → ProbeFails E P w i c

def Resists (E : Finset ℕ → Prop) (P : Finset ℕ) (w : ℕ → Fin n) : Prop :=
  ∀ i ∈ P, ResistsAt E P w i

theorem ResistsAt.mono (h : ResistsAt E P w i) (hEF : ∀ T, E T → F T)
    (hPQ : P ⊆ Q) : ResistsAt F Q w i :=
  fun c hc => (h c hc).map hEF hPQ (Equiv.refl _) (fun _ _ => rfl)

theorem Resists.map (h : Resists E P w) (hEF : ∀ T, E T → F T)
    (σ : Equiv.Perm (Fin n)) (ha : ∀ j ∈ P, f j = σ (w j)) : Resists F P f := by
  intro i hi d hd
  obtain ⟨b, rfl⟩ := σ.surjective d
  exact (h i hi b (fun he => hd ((congrArg σ he).trans (ha i hi).symm))).map
    hEF (Finset.Subset.refl _) σ ha

/-- Union of all resisting submasks. The erasure theorem below relates this
description to sequential deletion, with no tie-breaking convention. -/
noncomputable def core (E : Finset ℕ → Prop) (P : Finset ℕ) (w : ℕ → Fin n) : Finset ℕ := by
  classical
  exact P.filter fun i => ∃ Q ⊆ P, Resists E Q w ∧ i ∈ Q

theorem core_spec (E : Finset ℕ → Prop) (P : Finset ℕ) (w : ℕ → Fin n) :
    core E P w ⊆ P ∧ Resists E (core E P w) w ∧
      ∀ Q ⊆ P, Resists E Q w → Q ⊆ core E P w := by
  classical
  have largest : ∀ Q ⊆ P, Resists E Q w → Q ⊆ core E P w :=
    fun Q hQ hr i hi => Finset.mem_filter.mpr ⟨hQ hi, Q, hQ, hr, hi⟩
  refine ⟨Finset.filter_subset _ _, ?_, largest⟩
  intro i hi
  obtain ⟨_, Q, hQ, hr, hiQ⟩ := Finset.mem_filter.mp hi
  exact (hr i hiQ).mono (fun _ h => h) (largest Q hQ hr)

theorem core_mono (hEF : ∀ T, E T → F T) (hPQ : P ⊆ Q) :
    core E P w ⊆ core F Q w := by
  obtain ⟨hs, hr, _⟩ := core_spec E P w
  exact (core_spec F Q w).2.2 _ (hs.trans hPQ)
    (fun i hi => (hr i hi).mono hEF (Finset.Subset.refl _))

/-- An erasure with a surviving alternative leaves the answer unchanged. -/
theorem core_erase (hi : ¬ ResistsAt E P w i) :
    core E (P.erase i) w = core E P w := by
  obtain ⟨hs, hr, _⟩ := core_spec E P w
  refine Finset.Subset.antisymm (core_mono (fun _ h => h) (Finset.erase_subset _ _))
    ((core_spec E _ w).2.2 _ ?_ hr)
  intro j hj
  refine Finset.mem_erase.mpr ⟨?_, hs hj⟩
  rintro rfl
  exact hi ((hr j hj).mono (fun _ h => h) hs)

/-- Any sequence of legal erasures that ends in a resisting support
returns precisely the greatest resisting submask. -/
theorem core_of_erasures
    (steps : Relation.ReflTransGen
      (fun A B : Finset ℕ => ∃ i ∈ A, ¬ ResistsAt E A w i ∧ B = A.erase i) P Q)
    (done : Resists E Q w) : core E P w = Q := by
  have he : core E Q w = core E P w := by
    clear done
    induction steps with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i, _, hi, rfl⟩ := step
      exact (core_erase hi).trans ih
  rw [← he]
  exact Finset.Subset.antisymm (core_spec E Q w).1
    ((core_spec E Q w).2.2 _ (Finset.Subset.refl _) done)

/-- A hole in the final mask admits an alternative even when probed afresh. -/
theorem surviving_probe (hi : i ∈ P) (ho : i ∉ core E P w) :
    ∃ c, c ≠ w i ∧ ¬ ProbeFails E (core E P w) w i c := by
  obtain ⟨hs, hr, largest⟩ := core_spec E P w
  by_contra! hall
  have h : Resists E (insert i (core E P w)) w := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · intro c hc
      simpa only [ProbeFails, Finset.insert_idem] using hall c hc
    · exact (hr j hj).mono (fun _ h => h) (Finset.subset_insert _ _)
  exact ho (largest _ (Finset.insert_subset hi hs) h (Finset.mem_insert_self _ _))

/-- No additional site of a proper input is forced by propagating the
final pins. Both its original colour and a distinct colour remain. -/
theorem two_colours_at_hole (hw : Proper E w) (hi : i ∈ P) (ho : i ∉ core E P w) :
    ¬ Excluded E (core E P w) w i (w i) ∧
      ∃ c, c ≠ w i ∧ ¬ Excluded E (core E P w) w i c := by
  obtain ⟨c, hc, hsurv⟩ := surviving_probe hi ho
  refine ⟨fun h => h.sound hw (fun _ _ => rfl) rfl, c, hc, fun h => hsurv ⟨i, ?_⟩⟩
  intro d
  by_cases hd : d = c
  · subst d
    apply h.map (fun _ h => h) (Finset.subset_insert _ _) (Equiv.refl _)
    intro j hj
    exact Function.update_of_ne (fun he : j = i => ho (he ▸ hj)) _ _
  · exact .pin (Finset.mem_insert_self _ _) (by simpa using hd)

/-- Restrict both the pins and the edges. The outer computations have
exactly the same domain, including the same holes. -/
def induced (E : Finset ℕ → Prop) (S : Finset ℕ) (T : Finset ℕ) : Prop :=
  E T ∧ T ⊆ S

theorem core_restrict (E : Finset ℕ → Prop) (S P : Finset ℕ) (w : ℕ → Fin n) :
    core (induced E S) (P ∩ S) w = core (induced E S) (core E P w ∩ S) w := by
  obtain ⟨hs, hr, _⟩ := core_spec (induced E S) (P ∩ S) w
  refine Finset.Subset.antisymm ((core_spec _ _ _).2.2 _ ?_ hr)
    (core_mono (fun _ h => h) (Finset.inter_subset_inter (core_spec E P w).1
      (Finset.Subset.refl _)))
  exact Finset.subset_inter
    (core_mono (fun _ h => h.1) Finset.inter_subset_left)
    (hs.trans Finset.inter_subset_right)

/-- The support ignores colours outside the initial pins and commutes
with any permutation of the palette. -/
theorem core_map (σ : Equiv.Perm (Fin n)) (ha : ∀ j ∈ P, f j = σ (w j)) :
    core E P w = core E P f := by
  obtain ⟨hs, hr, largest⟩ := core_spec E P w
  obtain ⟨ht, htR, largest'⟩ := core_spec E P f
  refine Finset.Subset.antisymm
    (largest' _ hs (hr.map (fun _ h => h) σ (fun j hj => ha j (hs hj))))
    (largest _ ht (htR.map (fun _ h => h) σ.symm ?_))
  intro j hj
  rw [ha j (ht hj), Equiv.symm_apply_apply]

/-- Any proper word changing at most one resisting pin preserves all of them. -/
theorem Resists.agree (hr : Resists E P w) (hf : Proper E f)
    (hcard : (LockedCore.edits P w f).card ≤ 1) : ∀ i ∈ P, f i = w i := by
  intro i hi
  by_contra hne
  apply (hr i hi (f i) hne).no_completion hf rfl
  intro j hj hji
  by_contra hjne
  exact hji (Finset.card_le_one.mp hcard j (Finset.mem_filter.mpr ⟨hj, hjne⟩)
    i (Finset.mem_filter.mpr ⟨hi, hne⟩))

theorem core_subset_of_one_edit (hf : Proper E f)
    (hcard : (LockedCore.edits P w f).card ≤ 1) :
    core E P w ⊆ core E P f ∧ ∀ i ∈ core E P w, f i = w i := by
  obtain ⟨hs, hr, _⟩ := core_spec E P w
  have ha := hr.agree hf ((Finset.card_le_card (LockedCore.edits_mono hs)).trans hcard)
  exact ⟨(core_spec E P f).2.2 _ hs (hr.map (fun _ h => h) (Equiv.refl _) ha), ha⟩

/-- Equality of supports and equality of all retained labels. -/
theorem core_of_one_edit (hw : Proper E w) (hf : Proper E f)
    (hcard : (LockedCore.edits P w f).card ≤ 1) :
    core E P w = core E P f ∧ ∀ i ∈ core E P w, f i = w i := by
  obtain ⟨hs, ha⟩ := core_subset_of_one_edit hf hcard
  have he : LockedCore.edits P f w = LockedCore.edits P w f := by
    ext i
    simp only [LockedCore.edits, Finset.mem_filter]
    rw [ne_comm]
  exact ⟨Finset.Subset.antisymm hs
    (core_subset_of_one_edit hw (he.symm ▸ hcard : (LockedCore.edits P f w).card ≤ 1)).1, ha⟩

section Schur

variable {N : ℕ}

/-- Schur constraints as sets, so a repeated summand contributes one site. -/
def schurEdges (N : ℕ) (T : Finset ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ T = {x, y, x + y}

theorem proper_schur (hw : SchurColoring N w) : Proper (schurEdges N) w := by
  rintro T ⟨x, y, hx, hy, hxy, rfl⟩ c h
  have hxc := h x (by simp)
  exact hw x y hx hy hxy (hxc.trans (h y (by simp)).symm)
    ((h (x + y) (by simp)).trans hxc.symm)

theorem probeFails_of_blocks (h : LockedCore.Blocks N P w i c) :
    ProbeFails (schurEdges N) P w i c := by
  obtain ⟨x, y, hx, hy, hxy, hi, hrest⟩ := h
  refine ⟨i, fun d => ?_⟩
  by_cases hd : d = c
  · subst d
    apply Excluded.edge (T := {x, y, x + y}) ⟨x, y, hx, hy, hxy, rfl⟩ hi
    intro j hj hji b hb
    obtain ⟨hjP, hjc⟩ := hrest j hj hji
    exact .pin (Finset.mem_insert_of_mem hjP) (by rw [Function.update_of_ne hji, hjc]; exact hb)
  · exact .pin (Finset.mem_insert_self _ _) (by simpa using hd)

theorem lockedCore_subset (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) :
    LockedCore.core N P w ⊆ core (schurEdges N) P w := by
  obtain ⟨hs, hl, _⟩ := LockedCore.core_spec N P w
  exact (core_spec _ _ _).2.2 _ hs
    (fun i hi c hc => probeFails_of_blocks (hl i hi c hc))

/-- The existing path language permits an independent permutation at
every step. The conclusion aligns the labels on the retained sites only. -/
theorem core_renamedPath (hw : SchurColoring N w)
    (path : Relation.ReflTransGen (LockedCore.RenamedMove N 1) w f) :
    core (schurEdges N) (Finset.Icc 1 N) w = core (schurEdges N) (Finset.Icc 1 N) f ∧
    LockedCore.RenamedCompletion (core (schurEdges N) (Finset.Icc 1 N) w) w f := by
  have hpath : SchurColoring N f ∧
      core (schurEdges N) (Finset.Icc 1 N) w = core (schurEdges N) (Finset.Icc 1 N) f ∧
      LockedCore.RenamedCompletion (core (schurEdges N) (Finset.Icc 1 N) w) w f := by
    induction path with
    | refl => exact ⟨hw, rfl, Equiv.refl _, fun _ _ => rfl⟩
    | @tail g f _ move ih =>
      obtain ⟨hg, he, τ, hτ⟩ := ih
      obtain ⟨hf, σ, hσ⟩ := move
      obtain ⟨hs, ha⟩ := core_of_one_edit (proper_schur hg) (proper_schur (hf.comp_perm σ)) hσ
      have hm : core (schurEdges N) (Finset.Icc 1 N) f =
          core (schurEdges N) (Finset.Icc 1 N) (σ ∘ f) :=
        core_map σ (fun _ _ => rfl)
      refine ⟨hf, he.trans (hs.trans hm.symm), σ.trans τ, fun i hi => ?_⟩
      exact (congrArg τ (ha i (he ▸ hi))).trans (hτ i hi)
  exact hpath.2

end Schur

/-- A nonempty list at each site respecting all pins, with no further
singleton deletion possible. This allows colours without a full completion. -/
structure StableLists (E : Finset ℕ → Prop) (P : Finset ℕ) (w : ℕ → Fin n)
    (L : ℕ → Fin n → Prop) : Prop where
  nonempty : ∀ j, ∃ d, L j d
  pins : ∀ j ∈ P, ∀ d, L j d → d = w j
  closed : ∀ T, E T → ∀ i ∈ T, ∀ c, (∀ j ∈ T, j ≠ i → ∀ d, L j d → d = c) → ¬ L i c

/-- Any stable lists are contained in the lists left by the inductive rules. -/
theorem StableLists.survive {L : ℕ → Fin n → Prop} (hs : StableLists E P w L)
    (h : Excluded E P w i c) : ¬ L i c := by
  induction h with
  | pin hi hne => exact fun h => hne (hs.pins _ hi _ h)
  | edge hT hi _ ih =>
    apply hs.closed _ hT _ hi
    intro j hj hji d hd
    by_contra hne
    exact ih j hj hji d hne hd

/-- In the absence of conflict the surviving lists themselves are stable.
Consequently any exhaustive run of justified deletions reaching stable
lists leaves exactly these colours. -/
theorem stable_of_no_conflict (hc : ¬ Conflict E P w) :
    StableLists E P w (fun j d => ¬ Excluded E P w j d) := by
  constructor
  · intro j
    by_contra! h
    exact hc ⟨j, h⟩
  · intro j hj d hd
    by_contra hne
    exact hd (.pin hj hne)
  · intro T hT i hi c hrest h
    apply h
    apply Excluded.edge hT hi
    intro j hj hji d hd
    by_contra hne
    exact hd (hrest j hj hji d hne)

theorem StableLists.no_conflict {L : ℕ → Fin n → Prop} (hs : StableLists E P w L) :
    ¬ Conflict E P w := by
  rintro ⟨j, hj⟩
  obtain ⟨d, hd⟩ := hs.nonempty j
  exact hs.survive (hj d) hd

/-- Sequential erasure reaches the greatest resisting submask. -/
theorem core_reachable (E : Finset ℕ → Prop) (P : Finset ℕ) (w : ℕ → Fin n) :
    Relation.ReflTransGen
      (fun A B : Finset ℕ => ∃ i ∈ A, ¬ ResistsAt E A w i ∧ B = A.erase i) P (core E P w) := by
  by_cases hr : Resists E P w
  · have he := Finset.Subset.antisymm (core_spec E P w).1
      ((core_spec E P w).2.2 _ (Finset.Subset.refl _) hr)
    rw [he]
  · unfold Resists at hr
    push Not at hr
    obtain ⟨i, hi, hbad⟩ := hr
    rw [← core_erase hbad]
    exact .head ⟨i, hi, hbad, rfl⟩ (core_reachable E (P.erase i) w)
termination_by P.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

end ClassicalSchur.PropagatedCore
