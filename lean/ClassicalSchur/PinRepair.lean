/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.PeelingCore

/-!
# Connected repairs of self-supporting Schur pins

The pins are the fixed sites of a partial colouring in which every pinned site is blocked
in all its other colours. The connectivity argument works for any palette and interval.

Given a proper reassignment of the same pins that changes their partition, choose an
inclusion-minimal set of edits that still does this. Even a smaller pure permutation of
classes can be ruled out by self-support. Any choice of an entrant-to-leaver dependency
per endangered sum makes the minimal set strongly connected. We then pass to the
over-approximation available before a mask has been filled.
-/

namespace ClassicalSchur.PinRepair

open Finset ClassicalSchur.FutureBlockers

variable {k L : ℕ} {p q r : ℕ → Option (Fin k)} {D S : Finset ℕ}

/-- The same positions are coloured, regardless of their colours. -/
def SameSites (L : ℕ) (p q : ℕ → Option (Fin k)) : Prop :=
  ∀ i ∈ Icc 1 L, p i = none ↔ q i = none

/-- The partition is unchanged up to one permutation of the whole palette. -/
def Relabels (L : ℕ) (p q : ℕ → Option (Fin k)) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), ∀ i ∈ Icc 1 L, q i = (p i).map σ

/-- The sites changed in the interval. -/
def edits (L : ℕ) (p q : ℕ → Option (Fin k)) : Finset ℕ :=
  (Icc 1 L).filter fun i ↦ p i ≠ q i

/-- Use the final assignment at just the chosen sites. -/
def copyOn (p q : ℕ → Option (Fin k)) (D : Finset ℕ) (i : ℕ) : Option (Fin k) :=
  if i ∈ D then q i else p i

/-- A proper subrepair which changes the partition. -/
def ChangesPartition (L : ℕ) (p q : ℕ → Option (Fin k)) (D : Finset ℕ) : Prop :=
  D ⊆ edits L p q ∧ PartialSchurColoring L (copyOn p q D) ∧ ¬ Relabels L p (copyOn p q D)

private theorem color_transfer (hr : PartialSchurColoring L r)
    (h : ∀ c, ∃ t, ∀ i ∈ Icc 1 L, p i = some c → r i = some t) :
    PartialSchurColoring L p := by
  intro x y hx hy hxy c ha hb he
  obtain ⟨t, ht⟩ := h c
  exact hr x y hx hy hxy t (ht x (mem_Icc.mpr (by omega)) ha)
    (ht y (mem_Icc.mpr (by omega)) hb) (ht (x + y) (mem_Icc.mpr (by omega)) he)

/-- A self-supporting class still blocks every other pin if the entire class is
painted a single new colour in a proper assignment. -/
theorem no_entry (hp : SelfSupporting L p) (hr : PartialSchurColoring L r)
    {i : ℕ} (hi : i ∈ Icc 1 L) {a d t : Fin k} (ha : p i = some a) (hd : d ≠ a)
    (hclass : ∀ j ∈ Icc 1 L, p j = some d → r j = some t) : r i ≠ some t := by
  intro ht
  apply hp.2 i hi a ha d hd
  intro x y hx hy hxy c hx' hy' hz'
  have h1 : x ∈ Icc 1 L := mem_Icc.mpr (by omega)
  have h2 : y ∈ Icc 1 L := mem_Icc.mpr (by omega)
  have h3 : x + y ∈ Icc 1 L := mem_Icc.mpr (by omega)
  by_cases hcd : c = d
  · subst c
    have move (j : ℕ) (hj : j ∈ Icc 1 L)
        (he : Function.update p i (some d) j = some d) : r j = some t := by
      by_cases hji : j = i
      · exact hji ▸ ht
      rw [Function.update_of_ne hji] at he
      exact hclass j hj he
    exact hr x y hx hy hxy t (move x h1 hx') (move y h2 hy') (move (x + y) h3 hz')
  · have stay (j : ℕ) (he : Function.update p i (some d) j = some c) : p j = some c := by
      by_cases hji : j = i
      · subst j
        rw [Function.update_self] at he
        exact (hcd (Option.some.inj he).symm).elim
      rwa [Function.update_of_ne hji] at he
    exact hp.1 x y hx hy hxy c (stay x hx') (stay y hy') (stay (x + y) hz')

private theorem edited_colors (h : SameSites L p q) {i : ℕ} (hi : i ∈ edits L p q) :
    ∃ a b, p i = some a ∧ q i = some b := by
  obtain ⟨hi, hne⟩ := mem_filter.mp hi
  specialize h i hi
  cases e : p i <;> cases f : q i <;> simp_all

/-- An edit on whole classes acting by a permutation of the palette can be cancelled.
The other edits remain proper and still change the partition. -/
theorem cancel_relabel (hp : SelfSupporting L p) (hs : SameSites L p q)
    (hd : ChangesPartition L p q D) (hsub : S ⊆ D)
    (hr : Relabels L p (copyOn p q S)) : ChangesPartition L p q (D \ S) := by
  obtain ⟨σ, hσ⟩ := hr
  have eq (i : ℕ) (hi : i ∈ Icc 1 L) :
      copyOn p q D i = (copyOn p q (D \ S) i).map σ := by
    have hσ' := hσ i hi
    by_cases his : i ∈ S
    · simpa [copyOn, his, hsub his] using hσ'
    by_cases hid : i ∈ D
    · obtain ⟨a, b, ha, hb⟩ := edited_colors hs (hd.1 hid)
      have hfix : σ a = a := by simpa [copyOn, his, ha] using hσ'.symm
      suffices σ b = b by simp [copyOn, his, hid, hb, this]
      by_contra hmove
      have hdiff : σ.symm b ≠ a := by
        intro h
        have hb' := σ.apply_symm_apply b
        rw [h, hfix] at hb'
        exact hmove (hb' ▸ hfix)
      apply no_entry hp hd.2.1 hi ha hdiff (t := b) _ (by simp [copyOn, hid, hb])
      intro j hj he
      have key := hσ j hj
      rw [he, Option.map_some, Equiv.apply_symm_apply] at key
      by_cases hjs : j ∈ S
      · simpa [copyOn, hjs, hsub hjs] using key
      have hb' : σ.symm b = b := by simpa [copyOn, hjs, he] using key
      exact (hmove (by simpa [hb'] using σ.apply_symm_apply b)).elim
    · simpa [copyOn, his, hid] using hσ'
  refine ⟨fun _ hi ↦ hd.1 (mem_sdiff.mp hi).1, color_transfer hd.2.1 ?_, ?_⟩
  · exact fun c ↦ ⟨σ c, fun i hi he ↦ by rw [eq i hi, he, Option.map_some]⟩
  · rintro ⟨τ, hτ⟩
    apply hd.2.2
    refine ⟨τ.trans σ, fun i hi ↦ ?_⟩
    rw [eq i hi, hτ i hi, Option.map_map]
    rfl

/-- Triple of sites of a Schur sum. The finset treats a repeated summand once. -/
def SumSites (L : ℕ) (T : Finset ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ L ∧ T = {x, y, x + y}

private theorem not_mono (hp : PartialSchurColoring L p) {T} (h : SumSites L T)
    (c : Fin k) : ∃ i ∈ T, p i ≠ some c := by
  obtain ⟨x, y, hx, hy, he, rfl⟩ := h
  by_contra! mono
  exact hp x y hx hy he c (mono x (by simp)) (mono y (by simp)) (mono _ (by simp))

/-- At least one chosen arrow from an entrant to a leaver for each triple that
could become monochromatic while copying a subset of the changes. -/
def Covers (L : ℕ) (p r : ℕ → Option (Fin k)) (E : ℕ → ℕ → Prop) : Prop :=
  ∀ T, SumSites L T → ∀ c : Fin k, (∀ i ∈ T, p i = some c ∨ r i = some c) →
    ∃ i ∈ T, ∃ j ∈ T, p i ≠ some c ∧ r i = some c ∧
      p j = some c ∧ r j ≠ some c ∧ E i j

/-- A path may use only sites of the indicated set, including at internal steps. -/
def PathIn (D : Finset ℕ) (E : ℕ → ℕ → Prop) :=
  Relation.ReflTransGen (fun i j ↦ i ∈ D ∧ j ∈ D ∧ E i j)

/-- Pairwise directed reachability within D. -/
def StrongOn (D : Finset ℕ) (E : ℕ → ℕ → Prop) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, PathIn D E a b

/-- A successor-closed part of a repair gives a proper word by itself. -/
theorem Covers.proper_of_closed {E} (hc : Covers L p (copyOn p q D) E)
    (hsub : S ⊆ D) (hclosed : ∀ i ∈ S, ∀ j ∈ D, E i j → j ∈ S) :
    PartialSchurColoring L (copyOn p q S) := by
  intro x y hx hy he c hx' hy' hz'
  let T : Finset ℕ := {x, y, x + y}
  have hT : SumSites L T := ⟨x, y, hx, hy, he, rfl⟩
  have mono (i : ℕ) (hi : i ∈ T) : copyOn p q S i = some c := by
    simp only [T, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hx'
    · exact hy'
    · exact hz'
  have cover (i : ℕ) (hi : i ∈ T) : p i = some c ∨ copyOn p q D i = some c := by
    by_cases h : i ∈ S
    · exact Or.inr (by simpa [copyOn, h, hsub h] using mono i hi)
    exact Or.inl (by simpa [copyOn, h] using mono i hi)
  obtain ⟨i, hi, j, hj, hpi, -, hpj, hrj, edge⟩ := hc T hT c cover
  have iS : i ∈ S := by
    by_contra h
    exact hpi (by simpa [copyOn, h] using mono i hi)
  have jD : j ∈ D := by
    by_contra h
    exact hrj (by simp [copyOn, h, hpj])
  have jS := hclosed i iS j jD edge
  exact hrj (by simpa [copyOn, jD, jS] using mono j hj)

private theorem all_edits (hq : PartialSchurColoring L q) (hne : ¬ Relabels L p q) :
    ChangesPartition L p q (edits L p q) := by
  have he (i : ℕ) (hi : i ∈ Icc 1 L) : copyOn p q (edits L p q) i = q i := by
    by_cases h : p i = q i <;> simp [copyOn, edits, hi, h]
  refine ⟨Subset.rfl, PartialSchurColoring.anti_subPartial ?_ hq, ?_⟩
  · exact fun i hi c hc ↦ (he i hi).symm.trans hc
  · rintro ⟨σ, hσ⟩
    exact hne ⟨σ, fun i hi ↦ (he i hi).symm.trans (hσ i hi)⟩

/-- Every inclusion-minimal partition change has no proper nonempty strict subrepair,
even one acting only by a permutation. Every choice of covering arrows connects it strongly. -/
theorem minimal_repair_connected (hp : SelfSupporting L p)
    (hs : SameSites L p q) (hD : ChangesPartition L p q D)
    (hmin : ∀ S, ChangesPartition L p q S → ¬ S ⊂ D) :
    D.Nonempty ∧
      (∀ S ⊂ D, S.Nonempty → ¬ PartialSchurColoring L (copyOn p q S)) ∧
      ∀ E, Covers L p (copyOn p q D) E → StrongOn D E := by
  classical
  have nonempty : D.Nonempty := by
    by_contra! he
    apply hD.2.2
    refine ⟨Equiv.refl _, fun i _ ↦ ?_⟩
    simp [copyOn, he]
  have minimal : ∀ S ⊂ D, S.Nonempty → ¬ PartialSchurColoring L (copyOn p q S) := by
    intro S hS hnon hproper
    by_cases perm : Relabels L p (copyOn p q S)
    · obtain ⟨a, ha⟩ := hnon
      apply hmin _ (cancel_relabel hp hs hD hS.1 perm)
      exact ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp (h (hS.1 ha))).2 ha⟩
    · exact hmin S ⟨hS.1.trans hD.1, hproper, perm⟩ hS
  refine ⟨nonempty, minimal, ?_⟩
  intro E hc a ha b hb
  let S := D.filter (PathIn D E a)
  have sub : S ⊆ D := filter_subset _ _
  have aS : a ∈ S := mem_filter.mpr ⟨ha, Relation.ReflTransGen.refl⟩
  by_contra h
  have hlt : S ⊂ D := ⟨sub, fun h' ↦ h (mem_filter.mp (h' hb)).2⟩
  apply minimal S hlt ⟨a, aS⟩
  apply hc.proper_of_closed sub
  intro i hi j hj edge
  obtain ⟨hiD, reach⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hj, Relation.ReflTransGen.tail reach ⟨hiD, hj, edge⟩⟩

/-- Every proper repartition contains such a minimal repair using just its own edits. -/
theorem exists_minimal_connected_repair (hp : SelfSupporting L p)
    (hs : SameSites L p q) (hq : PartialSchurColoring L q) (hne : ¬ Relabels L p q) :
    ∃ D, ChangesPartition L p q D ∧ D.Nonempty ∧
      (∀ S ⊂ D, S.Nonempty → ¬ PartialSchurColoring L (copyOn p q S)) ∧
      ∀ E, Covers L p (copyOn p q D) E → StrongOn D E := by
  classical
  obtain ⟨D, hD, hmin⟩ := Finset.isWellFounded_ssubset.has_min
    {A : Finset ℕ | ChangesPartition L p q A} ⟨_, all_edits hq hne⟩
  change ChangesPartition L p q D at hD
  exact ⟨D, hD, minimal_repair_connected hp hs hD hmin⟩

/-! ### A necessary test before refilling a mask -/

/-- Freeze exactly the pins outside the proposed holes. -/
def keep (p : ℕ → Option (Fin k)) (H : Finset ℕ) (i : ℕ) : Option (Fin k) :=
  if i ∈ H then none else p i

/-- Old colour or an alternative allowed by every retained pin, on a pin site only. -/
def Allows (L : ℕ) (p : ℕ → Option (Fin k)) (H : Finset ℕ) (i : ℕ) (c : Fin k) : Prop :=
  p i ≠ none ∧ (p i = some c ∨
    i ∈ H ∧ PartialSchurColoring L (Function.update (keep p H) i (some c)))

/-- One parallel pass of singleton restoration on the core. -/
noncomputable def flexible (L : ℕ) (p : ℕ → Option (Fin k)) (H : Finset ℕ) : Finset ℕ := by
  classical
  exact H.filter fun i ↦ ∃ c, p i ≠ some c ∧ Allows L p H i c

/-- A possible dependency, computed from the old pins and proposed erasures alone.
The third site must be a pin currently admitting the destination colour. -/
def MaskEdge (L : ℕ) (p : ℕ → Option (Fin k)) (H : Finset ℕ) (i j : ℕ) : Prop :=
  i ∈ H ∧ j ∈ H ∧ ∃ c, p i ≠ some c ∧ p j = some c ∧
    ∃ T, SumSites L T ∧ i ∈ T ∧ j ∈ T ∧ ∀ x ∈ T, Allows L p H x c

variable {H : Finset ℕ}

private theorem trial_sub (h : D ⊆ H) {i : ℕ} {c : Fin k} (hr : copyOn p q D i = some c) :
    SubPartial L (Function.update (keep p H) i (some c)) (copyOn p q D) := by
  intro j _ d he
  by_cases hji : j = i
  · subst j
    rw [Function.update_self] at he
    exact hr.trans he
  rw [Function.update_of_ne hji] at he
  by_cases hj : j ∈ H
  · simp [keep, hj] at he
  have hjD : j ∉ D := fun hx ↦ hj (h hx)
  simpa [keep, copyOn, hj, hjD] using he

private theorem old_or_new_allowed (hs : SameSites L p q) (hd : ChangesPartition L p q D)
    (h : D ⊆ H) {i : ℕ} {c : Fin k}
    (hv : p i = some c ∨ copyOn p q D i = some c) : Allows L p H i c := by
  by_cases hold : p i = some c
  · exact ⟨by simp [hold], Or.inl hold⟩
  have hr := hv.resolve_left hold
  have hi : i ∈ D := by
    by_contra hi
    exact hold (by simpa [copyOn, hi] using hr)
  obtain ⟨a, _, ha, -⟩ := edited_colors hs (hd.1 hi)
  refine ⟨by simp [ha], Or.inr ⟨h hi, PartialSchurColoring.anti_subPartial ?_ hd.2.1⟩⟩
  exact trial_sub h hr

theorem ChangesPartition.survives (hd : ChangesPartition L p q D)
    (hs : SameSites L p q) (h : D ⊆ H) : D ⊆ flexible L p H := by
  classical
  intro i hi
  obtain ⟨_, b, -, hb⟩ := edited_colors hs (hd.1 hi)
  have diff := (mem_filter.mp (hd.1 hi)).2
  rw [hb] at diff
  unfold flexible
  exact mem_filter.mpr ⟨h hi, b, diff, old_or_new_allowed hs hd h
    (Or.inr (by simp [copyOn, hi, hb]))⟩

/-- The pre-refill graph covers every threatened sum of an actual subrepair in the mask. -/
theorem mask_covers (hp : PartialSchurColoring L p) (hs : SameSites L p q)
    (hd : ChangesPartition L p q D) (h : D ⊆ H) :
    Covers L p (copyOn p q D) (MaskEdge L p H) := by
  intro T hT c hc
  obtain ⟨i, hi, hpi⟩ := not_mono hp hT c
  obtain ⟨j, hj, hrj⟩ := not_mono hd.2.1 hT c
  have hri := (hc i hi).resolve_left hpi
  have hpj := (hc j hj).resolve_right hrj
  have hiD : i ∈ D := by
    by_contra h'
    exact hpi (by simpa [copyOn, h'] using hri)
  have hjD : j ∈ D := by
    by_contra h'
    exact hrj (by simp [copyOn, h', hpj])
  exact ⟨i, hi, j, hj, hpi, hri, hpj, hrj, h hiD, h hjD, c, hpi, hpj, T, hT, hi, hj,
    fun x hx ↦ old_or_new_allowed hs hd h (hc x hx)⟩

/-- The component computed from the erasures. Every mask edge already has both ends in H. -/
noncomputable def component (L : ℕ) (p : ℕ → Option (Fin k)) (H : Finset ℕ) (a : ℕ) :
    Finset ℕ := by
  classical
  let R := Relation.ReflTransGen (MaskEdge L p H)
  exact H.filter fun b ↦ R a b ∧ R b a

private theorem forget_path {E a b} (h : PathIn D E a b) : Relation.ReflTransGen E a b := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail edge.2.2

/-- One and the same subrepair survives recomputing the domains and the component
after resetting any collection of other holes. -/
theorem exists_mask_repair (hp : SelfSupporting L p) (hs : SameSites L p q)
    (hq : PartialSchurColoring L q) (hne : ¬ Relabels L p q) (hmask : edits L p q ⊆ H) :
    ∃ D, ChangesPartition L p q D ∧ D.Nonempty ∧ D ⊆ H ∧
      ∀ B, D ⊆ B → D ⊆ flexible L p B ∧ StrongOn D (MaskEdge L p B) ∧
        ∀ a ∈ D, D ⊆ component L p B a := by
  classical
  obtain ⟨D, hd, hn, -, hstrong⟩ := exists_minimal_connected_repair hp hs hq hne
  refine ⟨D, hd, hn, hd.1.trans hmask, fun B hB ↦ ?_⟩
  have conn := hstrong _ (mask_covers hp.1 hs hd hB)
  refine ⟨hd.survives hs hB, conn, ?_⟩
  intro a ha b hb
  unfold component
  exact mem_filter.mpr ⟨hB hb, forget_path (conn a ha b hb), forget_path (conn b hb a ha)⟩

/-! ### Recursive rejection certificates -/

/-- A contradiction tree on a partial assignment. Branches need only use pin sites.
A singleton propagation chain has all but one child closed by immediate conflicts. -/
inductive Impossible (L : ℕ) (p : ℕ → Option (Fin k)) : (ℕ → Option (Fin k)) → Prop
  | conflict {u} (h : ¬ PartialSchurColoring L u) : Impossible L p u
  | branch {u} (i : ℕ) (hi : i ∈ Icc 1 L) (hpin : p i ≠ none)
      (children : ∀ c : Fin k, Impossible L p (Function.update u i (some c))) :
      Impossible L p u

theorem Impossible.sound {u} (h : Impossible L p u) (hs : SameSites L p q)
    (hq : PartialSchurColoring L q) : ¬ SubPartial L u q := by
  induction h with
  | conflict hc => exact fun hsub ↦ hc (PartialSchurColoring.anti_subPartial hsub hq)
  | @branch u i hi hpin _ ih =>
    intro hsub
    cases e : q i with
    | none => exact hpin ((hs i hi).mpr e)
    | some c =>
      apply ih c
      intro j hj a he
      by_cases hji : j = i
      · subst j
        rw [Function.update_self] at he
        exact e.trans he
      rw [Function.update_of_ne hji] at he
      exact hsub j hj a he

/-- Reasons for rejecting a mask. The application supplies the necessary size or
colour predicate. A block of mutually reachable sites is tested with all other pins reset. -/
inductive Rejected (L : ℕ) (p : ℕ → Option (Fin k)) (Pass : Finset ℕ → Prop) :
    Finset ℕ → Prop
  | small {B} (h : ¬ Pass B) : Rejected L p Pass B
  | restore {B} (next : Rejected L p Pass (flexible L p B)) : Rejected L p Pass B
  | probe {B} (i : ℕ)
      (blocked : ∀ c, p i ≠ some c → Impossible L p (Function.update (keep p B) i (some c)))
      (next : Rejected L p Pass (B.erase i)) : Rejected L p Pass B
  | split {B} (parts : ∀ a ∈ B, Rejected L p Pass (component L p B a)) :
      Rejected L p Pass B

/-- No sequence of the certified tests can reject a mask that admits a new partition.
The numerical premise is explicit and concerns only the core sites. -/
theorem Rejected.relabels {Pass : Finset ℕ → Prop} (reject : Rejected L p Pass H)
    (hp : SelfSupporting L p) (hs : SameSites L p q) (hq : PartialSchurColoring L q)
    (hmask : edits L p q ⊆ H)
    (necessary : ∀ A B, ChangesPartition L p q A → A ⊆ B → Pass B) : Relabels L p q := by
  by_contra hne
  obtain ⟨D, hd, ⟨a, ha⟩, sub, key⟩ := exists_mask_repair hp hs hq hne hmask
  have same : SameSites L p (copyOn p q D) := by
    intro i hi
    by_cases h : i ∈ D
    · simpa [copyOn, h] using hs i hi
    simp [copyOn, h]
  clear hmask
  induction reject with
  | small h => exact h (necessary D _ hd sub)
  | restore _ ih => exact ih (key _ sub).1
  | probe i blocked _ ih =>
    apply ih
    intro j hj
    refine mem_erase.mpr ⟨?_, sub hj⟩
    intro hji
    subst j
    obtain ⟨_, b, -, hb⟩ := edited_colors hs (hd.1 hj)
    have hdiff := (mem_filter.mp (hd.1 hj)).2
    rw [hb] at hdiff
    exact (blocked b hdiff).sound same hd.2.1 (trial_sub sub (by simp [copyOn, hj, hb]))
  | split _ ih => exact ih a (sub ha) ((key _ sub).2.2 a ha)

/-- A bound with no catalogue or length-specific hypotheses. -/
def TwoClasses (p : ℕ → Option (Fin k)) (B : Finset ℕ) : Prop :=
  ∃ i ∈ B, ∃ j ∈ B, p i ≠ none ∧ p j ≠ none ∧ p i ≠ p j

theorem ChangesPartition.two_classes (hd : ChangesPartition L p q D) (hp : SelfSupporting L p)
    (hs : SameSites L p q) (h : D ⊆ H) : TwoClasses p H := by
  have hn : D.Nonempty := by
    by_contra! he
    exact hd.2.2 ⟨Equiv.refl _, fun i _ ↦ by simp [copyOn, he]⟩
  obtain ⟨i, hi⟩ := hn
  obtain ⟨a, b, ha, hb⟩ := edited_colors hs (hd.1 hi)
  obtain ⟨hI, hdiff⟩ := mem_filter.mp (hd.1 hi)
  have hba : b ≠ a := fun e ↦ hdiff (by rw [ha, hb, e])
  have ex : ∃ j ∈ D, p j = some b := by
    by_contra! untouched
    apply no_entry hp hd.2.1 hI ha hba (t := b) _ (by simp [copyOn, hi, hb])
    intro j _ hj
    have hj' : j ∉ D := fun he ↦ untouched j he hj
    simp [copyOn, hj', hj]
  obtain ⟨j, hj, hjb⟩ := ex
  exact ⟨i, h hi, j, h hj, by simp [ha], by simp [hjb], by rw [ha, hjb]; simp [Ne.symm hba]⟩

/-- With the universal two-class test alone, rejection certifies that every proper
refill respecting the fixed pins preserves their partition up to renaming. -/
theorem Rejected.relabels_of_two_classes (reject : Rejected L p (TwoClasses p) H)
    (hp : SelfSupporting L p) (hs : SameSites L p q) (hq : PartialSchurColoring L q)
    (hmask : edits L p q ⊆ H) : Relabels L p q :=
  reject.relabels hp hs hq hmask (fun _ _ hd h ↦ hd.two_classes hp hs h)

/-- Apply a rejected mask to the full search word. Sites outside the core are unrestricted.
A single permutation matches the entire original pinned partition. -/
theorem Rejected.full_word (reject : Rejected L p (TwoClasses p) H)
    (hp : SelfSupporting L p) {w : ℕ → Fin k} (hw : SchurColoring L w)
    (fixed : ∀ i ∈ Icc 1 L, i ∉ H → ∀ c, p i = some c → w i = c) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i ∈ Icc 1 L, ∀ c, p i = some c → w i = σ c := by
  let q := fun i ↦ (p i).map (fun _ ↦ w i)
  have hs : SameSites L p q := by
    intro i _
    cases e : p i <;> simp [q, e]
  have hq : PartialSchurColoring L q := by
    apply PartialSchurColoring.anti_subPartial _ (partialSchurColoring_some_iff.mpr hw)
    intro i _ c hc
    cases e : p i <;> simp [q, e] at hc
    simp [hc]
  have sub : edits L p q ⊆ H := by
    intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    by_contra he
    apply hd
    cases e : p i with
    | none => simp [q, e]
    | some c => simp [q, e, fixed i hi he c e]
  obtain ⟨σ, hσ⟩ := reject.relabels_of_two_classes hp hs hq sub
  exact ⟨σ, fun i hi c hc ↦ by simpa [q, hc] using hσ i hi⟩

/-- Holding one other pin of the old colour fixes its image under any relabeling.
This criterion does not require a specific replacement colour for the pivot. -/
theorem anchored_pivot {w : ℕ → Fin k}
    (fixed : ∀ i ∈ Icc 1 L, i ∉ H → ∀ c, p i = some c → w i = c)
    {x y : ℕ} {c : Fin k} (hx : x ∈ Icc 1 L) (hy : y ∈ Icc 1 L) (hkeep : y ∉ H)
    (px : p x = some c) (py : p y = some c) (move : w x ≠ c) :
    ¬ ∃ σ : Equiv.Perm (Fin k), ∀ i ∈ Icc 1 L, ∀ a, p i = some a → w i = σ a := by
  rintro ⟨σ, hσ⟩
  exact move ((hσ x hx c px).trans ((hσ y hy c py).symm.trans (fixed y hy hkeep c py)))

/-- A proper answer with an anchored change survives the universal mask screen. -/
theorem anchored_pivot_survives (hp : SelfSupporting L p)
    {w : ℕ → Fin k} (hw : SchurColoring L w)
    (fixed : ∀ i ∈ Icc 1 L, i ∉ H → ∀ c, p i = some c → w i = c)
    {x y : ℕ} {c : Fin k} (hx : x ∈ Icc 1 L) (hy : y ∈ Icc 1 L) (hkeep : y ∉ H)
    (px : p x = some c) (py : p y = some c) (move : w x ≠ c) :
    ¬ Rejected L p (TwoClasses p) H := by
  intro reject
  exact anchored_pivot fixed hx hy hkeep px py move (reject.full_word hp hw fixed)


/-! ### An obstruction on two translated sites -/

/-- A putative value at x would block the same colour at both translates of
a pair spaced by d. If both translates are confined to two colours, the
remaining colour at both would give a monochromatic sum with d. -/
theorem translated_pair {w : ℕ → Fin k} (hw : SchurColoring L w)
    {d s x : ℕ} {a b : Fin k} (hd : 0 < d) (hs : 0 < s) (hx : 0 < x)
    (bound : x + s + d ≤ L) (gap : w d = a) (left : w s = b) (right : w (s + d) = b)
    (u : w (x + s) = a ∨ w (x + s) = b)
    (v : w (x + s + d) = a ∨ w (x + s + d) = b) : w x ≠ b := by
  intro move
  have l := hw x s hx hs (by omega) (move.trans left.symm)
  have r := hw x (s+d) hx (by omega) (by omega) (move.trans right.symm)
  rw [← Nat.add_assoc] at r
  have hu := u.resolve_right (fun e ↦ l (e.trans move.symm))
  have hv := v.resolve_right (fun e ↦ r (e.trans move.symm))
  exact hw (x+s) d (by omega) hd bound (hu.trans gap.symm) (hv.trans hu.symm)

private theorem six_palette (σ : Equiv.Perm (Fin 6)) {c : Fin 6}
    (h₀ : c ≠ σ 0) (h₁ : c ≠ σ 1) (h₄ : c ≠ σ 4) (h₅ : c ≠ σ 5) :
    c = σ 2 ∨ c = σ 3 := by
  obtain ⟨i, rfl⟩ := σ.surjective c
  have cases₆ : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases cases₆ i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h₀ rfl).elim
  · exact (h₁ rfl).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (h₄ rfl).elim
  · exact (h₅ rfl).elim

private theorem banSum {w : ℕ → Fin 6} (hw : SchurColoring L w)
    (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x+y ≤ L) {t : Fin 6}
    (a : w x = t) (b : w y = t) : w (x+y) ≠ t :=
  fun e ↦ hw x y hx hy h (a.trans b.symm) (e.trans a.symm)

/-- The 14 retained pins from the 533 and 538 repair probes suffice from length 382.
The other sites, including 364, are unrestricted. A permutation allows any naming
of the six colours. -/
theorem forbid_182 {w : ℕ → Fin 6} (hw : SchurColoring L w) (bound : 382 ≤ L)
    (σ : Equiv.Perm (Fin 6))
    (h5 : w 5 = σ 2) (h9 : w 9 = σ 3) (h14 : w 14 = σ 3)
    (h20 : w 20 = σ 0) (h43 : w 43 = σ 4) (h87 : w 87 = σ 5)
    (h98 : w 98 = σ 0) (h104 : w 104 = σ 5) (h109 : w 109 = σ 5)
    (h153 : w 153 = σ 4) (h171 : w 171 = σ 0) (h186 : w 186 = σ 1)
    (h234 : w 234 = σ 4) (h382 : w 382 = σ 1) : w 182 ≠ σ 3 := by
  have ban := banSum hw
  apply translated_pair hw (d := 5) (s := 9) (by decide) (by decide) (by decide)
    (by omega) h5 h9 h14
  · apply six_palette σ
    · exact ban 20 171 (by decide) (by decide) (by omega) h20 h171
    · exact fun h ↦ ban 191 191 (by decide) (by decide) bound h h h382
    · exact fun h ↦ ban 43 191 (by decide) (by decide) (by omega) h43 h h234
    · exact ban 87 104 (by decide) (by decide) (by omega) h87 h104
  · apply six_palette σ
    · exact ban 98 98 (by decide) (by decide) (by omega) h98 h98
    · exact fun h ↦ ban 186 196 (by decide) (by decide) bound h186 h h382
    · exact ban 43 153 (by decide) (by decide) (by omega) h43 h153
    · exact ban 87 109 (by decide) (by decide) (by omega) h87 h109

/-- Retained pins shared by the two observed cores. Sites are numbered from one.
The first fourteen entries supply the translated-pair obstruction. -/
def pairAnchors : List (ℕ × Fin 6) :=
  [(5, 2), (9, 3), (14, 3), (20, 0), (43, 4), (87, 5), (98, 0),
   (104, 5), (109, 5), (153, 4), (171, 0), (186, 1), (234, 4), (382, 1),
   (91, 0), (455, 0), (139, 4), (407, 4), (255, 5), (437, 5),
   (99, 2), (265, 2), (281, 2)]

/-- Eleven further anchors propagate the two forced assignments to three more sites. -/
def chainAnchors : List (ℕ × Fin 6) :=
  pairAnchors ++ [(175, 0), (180, 0), (366, 0), (144, 4), (312, 4), (393, 4),
    (82, 5), (193, 5), (344, 5), (272, 2), (164, 1)]

/-- Twenty-three retained sites force the two pins from the length-533 probe.
This holds already at length 455, with every other site unrestricted. -/
theorem forced_pair {w : ℕ → Fin 6} (hw : SchurColoring L w) (bound : 455 ≤ L)
    (σ : Equiv.Perm (Fin 6)) (h : ∀ i c, (i, c) ∈ pairAnchors → w i = σ c) :
    w 182 = σ 1 ∧ w 364 = σ 3 := by
  have ban := banSum hw
  have h₃ := forbid_182 hw (by omega) σ
    (h 5 2 (by decide)) (h 9 3 (by decide)) (h 14 3 (by decide))
    (h 20 0 (by decide)) (h 43 4 (by decide)) (h 87 5 (by decide))
    (h 98 0 (by decide)) (h 104 5 (by decide)) (h 109 5 (by decide))
    (h 153 4 (by decide)) (h 171 0 (by decide)) (h 186 1 (by decide))
    (h 234 4 (by decide)) (h 382 1 (by decide))
  have p : w 182 = σ 1 := by
    by_contra h₁
    have h₀ : w 182 ≠ σ 0 :=
      ban 91 91 (by decide) (by decide) (by omega) (h 91 0 (by decide)) (h 91 0 (by decide))
    have h₂ : w 182 ≠ σ 2 := fun e ↦
      ban 99 182 (by decide) (by decide) (by omega) (h 99 2 (by decide)) e (h 281 2 (by decide))
    have h₄ : w 182 ≠ σ 4 :=
      ban 43 139 (by decide) (by decide) (by omega) (h 43 4 (by decide)) (h 139 4 (by decide))
    have h₅ : w 182 ≠ σ 5 := fun e ↦
      ban 182 255 (by decide) (by decide) (by omega) e (h 255 5 (by decide)) (h 437 5 (by decide))
    exact (six_palette σ h₀ h₁ h₄ h₅).elim h₂ h₃
  refine ⟨p, ?_⟩
  have h₀ : w 364 ≠ σ 0 := fun e ↦
    ban 91 364 (by decide) (by decide) bound (h 91 0 (by decide)) e (h 455 0 (by decide))
  have h₁ : w 364 ≠ σ 1 :=
    ban 182 182 (by decide) (by decide) (by omega) p p
  have h₂ : w 364 ≠ σ 2 :=
    ban 99 265 (by decide) (by decide) (by omega) (h 99 2 (by decide)) (h 265 2 (by decide))
  have h₄ : w 364 ≠ σ 4 := fun e ↦
    ban 43 364 (by decide) (by decide) (by omega) (h 43 4 (by decide)) e (h 407 4 (by decide))
  have h₅ : w 364 ≠ σ 5 :=
    ban 109 255 (by decide) (by decide) (by omega) (h 109 5 (by decide)) (h 255 5 (by decide))
  exact (six_palette σ h₀ h₁ h₄ h₅).resolve_left h₂

/-- The entire five-site switch suggested by the length-538 pins is frozen
from length 537 on. The only prescribed colours are the listed anchors. -/
theorem forced_chain {w : ℕ → Fin 6} (hw : SchurColoring L w) (bound : 537 ≤ L)
    (σ : Equiv.Perm (Fin 6)) (h : ∀ i c, (i, c) ∈ chainAnchors → w i = σ c) :
    w 182 = σ 1 ∧ w 364 = σ 3 ∧ w 350 = σ 2 ∧ w 355 = σ 1 ∧ w 537 = σ 3 := by
  obtain ⟨p, q⟩ := forced_pair hw (by omega) σ
    (fun i c hi ↦ h i c (List.mem_append_left _ hi))
  have ban := banSum hw
  have r : w 350 = σ 2 := by
    have h₀ : w 350 ≠ σ 0 :=
      ban 175 175 (by decide) (by decide) (by omega) (h 175 0 (by decide)) (h 175 0 (by decide))
    have h₁ : w 350 ≠ σ 1 :=
      ban 164 186 (by decide) (by decide) (by omega) (h 164 1 (by decide)) (h 186 1 (by decide))
    have h₃ : w 350 ≠ σ 3 := fun e ↦
      ban 14 350 (by decide) (by decide) (by omega) (h 14 3 (by decide)) e q
    have h₄ : w 350 ≠ σ 4 := fun e ↦
      ban 43 350 (by decide) (by decide) (by omega) (h 43 4 (by decide)) e (h 393 4 (by decide))
    have h₅ : w 350 ≠ σ 5 := fun e ↦
      ban 87 350 (by decide) (by decide) (by omega) (h 87 5 (by decide)) e (h 437 5 (by decide))
    exact (six_palette σ h₀ h₁ h₄ h₅).resolve_right h₃
  have s : w 355 = σ 1 := by
    by_contra h₁
    have h₀ : w 355 ≠ σ 0 :=
      ban 175 180 (by decide) (by decide) (by omega) (h 175 0 (by decide)) (h 180 0 (by decide))
    have h₂ : w 355 ≠ σ 2 :=
      ban 5 350 (by decide) (by decide) (by omega) (h 5 2 (by decide)) r
    have h₃ : w 355 ≠ σ 3 := fun e ↦
      ban 9 355 (by decide) (by decide) (by omega) (h 9 3 (by decide)) e q
    have h₄ : w 355 ≠ σ 4 :=
      ban 43 312 (by decide) (by decide) (by omega) (h 43 4 (by decide)) (h 312 4 (by decide))
    have h₅ : w 355 ≠ σ 5 := fun e ↦
      ban 82 355 (by decide) (by decide) (by omega) (h 82 5 (by decide)) e (h 437 5 (by decide))
    exact (six_palette σ h₀ h₁ h₄ h₅).elim h₂ h₃
  refine ⟨p, q, r, s, ?_⟩
  have h₀ : w 537 ≠ σ 0 :=
    ban 171 366 (by decide) (by decide) bound (h 171 0 (by decide)) (h 366 0 (by decide))
  have h₁ : w 537 ≠ σ 1 :=
    ban 182 355 (by decide) (by decide) bound p s
  have h₂ : w 537 ≠ σ 2 :=
    ban 265 272 (by decide) (by decide) bound (h 265 2 (by decide)) (h 272 2 (by decide))
  have h₄ : w 537 ≠ σ 4 :=
    ban 144 393 (by decide) (by decide) bound (h 144 4 (by decide)) (h 393 4 (by decide))
  have h₅ : w 537 ≠ σ 5 :=
    ban 193 344 (by decide) (by decide) bound (h 193 5 (by decide)) (h 344 5 (by decide))
  exact (six_palette σ h₀ h₁ h₄ h₅).resolve_left h₂

end ClassicalSchur.PinRepair
