/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Basic

/-!
# Blockers on either side of a blank

Each set represents
one color class. The fixed sites may include previously filled sites in
the upper window. A new obstruction at a blank must use a fixed lower
site whose index is the gap between the blank and a newly filled site.
-/

namespace ClassicalSchur.TwoSidedBlockers

/-- Any two sites in this window have sum above the window. -/
def InWindow (n s : ℕ) : Prop := n < s ∧ s ≤ 2 * n + 1

/-- Unsigned distance of two sites. -/
def gap (s t : ℕ) : ℕ := max s t - min s t

/-- A fresh, individually legal site whose gap from the target has the fixed color. -/
def Blocker (F : Set ℕ) (n t s : ℕ) : Prop :=
  InWindow n s ∧ s ≠ t ∧ s ∉ F ∧ gap s t ∈ F ∧ gap s t ≤ n ∧ SumFree (insert s F)

variable {F G T : Set ℕ} {n t s : ℕ}

private theorem gap_not_mem (h : SumFree F) (hs : s ∈ F) (ht : t ∈ F) :
    gap s t ∉ F := by
  intro hd
  rcases le_total s t with hst | hts
  · apply h _ hs _ hd
    rwa [show s + gap s t = t by unfold gap; omega]
  · apply h _ ht _ hd
    rwa [show t + gap s t = s by unfold gap; omega]

/-- Single insertions and the pairwise gap test suffice throughout the window. -/
theorem sumFree_union (hF : ∀ x ∈ F, x ≤ 2 * n + 1) (hgood : SumFree F)
    (hT : ∀ x ∈ T, InWindow n x) (hone : ∀ x ∈ T, SumFree (insert x F))
    (hpairs : ∀ x ∈ T, ∀ y ∈ T, gap x y ∉ F) : SumFree (F ∪ T) := by
  have mixed : ∀ x ∈ T, ∀ y ∈ F, x + y ∉ F ∪ T := by
    intro x hx y hy hsum
    rcases hsum with hz | hz
    · exact hone x hx x (Or.inl rfl) y (Or.inr hy) (Or.inr hz)
    · apply hpairs x hx _ hz
      rwa [show gap x (x + y) = y by unfold gap; omega]
  intro x hx y hy hsum
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rcases hsum with hz | hz
    · exact hgood _ hx _ hy hz
    · exact hone _ hz _ (Or.inr hx) _ (Or.inr hy) (Or.inl rfl)
  · exact mixed _ hy _ hx (add_comm x y ▸ hsum)
  · exact mixed _ hx _ hy hsum
  · have hbound : x + y ≤ 2 * n + 1 :=
      hsum.elim (hF _) (fun hz => (hT _ hz).2)
    have hnx := (hT x hx).1
    have hny := (hT y hy).1
    omega

/-- Assigning sites on either side of a legal target blocks that target exactly
when the new assignments include one of its blockers. -/
theorem blocked_iff (ht : InWindow n t) (hF : ∀ x ∈ F, x ≤ 2 * n + 1)
    (hT : ∀ s ∈ T, InWindow n s ∧ s ≠ t ∧ s ∉ F)
    (hlegal : SumFree (insert t F)) (hgood : SumFree (F ∪ T)) :
    ¬ SumFree (insert t (F ∪ T)) ↔ ∃ s ∈ T, Blocker F n t s := by
  have hbase : SumFree F := fun _ hx _ hy hz =>
    hgood _ (Or.inl hx) _ (Or.inl hy) (Or.inl hz)
  have hone : ∀ s ∈ T, SumFree (insert s F) := by
    intro s hs
    have hsub : insert s F ⊆ F ∪ T := Set.insert_subset (Or.inr hs) Set.subset_union_left
    exact fun _ hx _ hy hz => hgood _ (hsub hx) _ (hsub hy) (hsub hz)
  constructor
  · intro hbad
    by_contra hnone
    have noGap : ∀ s ∈ T, gap s t ∉ F := by
      intro s hs hd
      obtain ⟨hw, hne, hf⟩ := hT s hs
      refine hnone ⟨s, hs, hw, hne, hf, hd, ?_, hone s hs⟩
      unfold InWindow at hw ht
      unfold gap
      omega
    apply hbad
    rw [← Set.union_insert]
    apply sumFree_union hF hbase
    · rintro x (rfl | hx)
      · exact ht
      · exact (hT x hx).1
    · rintro x (rfl | hx)
      · exact hlegal
      · exact hone x hx
    · rintro x (rfl | hx) y (rfl | hy)
      · exact fun hd => gap_not_mem hlegal (Or.inl rfl) (Or.inl rfl) (Or.inr hd)
      · simpa only [gap, max_comm, min_comm] using noGap y hy
      · exact noGap x hx
      · exact fun hd => gap_not_mem hgood (Or.inr hx) (Or.inr hy) (Or.inl hd)
  · rintro ⟨s, hs, _, _, _, hd, _⟩ h
    exact gap_not_mem h (Or.inr (Or.inr hs)) (Or.inl rfl) (Or.inr (Or.inl hd))

/-- All individually admissible blockers coexist. This part only needs the
chosen sites to be in the window, regardless of the location of the target. -/
theorem realize (hF : ∀ x ∈ F, x ≤ 2 * n + 1)
    (hgood : SumFree F) (hT : ∀ s ∈ T, Blocker F n t s) : SumFree (F ∪ T) := by
  apply sumFree_union hF hgood (fun x hx => (hT x hx).1)
    (fun x hx => (hT x hx).2.2.2.2.2)
  intro x hx y hy hd
  obtain ⟨_, _, _, hxt, _⟩ := hT x hx
  obtain ⟨_, _, _, hyt, _⟩ := hT y hy
  -- Opposite sides of t give a sum of gaps. On the same side, one gap
  -- from t is the sum of the other and the separation of x and y.
  have rel : gap x y = gap x t + gap y t ∨
      gap x t = gap x y + gap y t ∨ gap y t = gap x y + gap x t := by
    unfold gap
    omega
  rcases rel with h | h | h
  · exact hgood _ hxt _ hyt (h ▸ hd)
  · exact hgood _ hd _ hyt (h ▸ hxt)
  · exact hgood _ hd _ hxt (h ▸ hyt)

/-- The shared gap would have to belong to both fixed classes. -/
theorem blockers_disjoint (h : Disjoint F G) :
    Disjoint {s | Blocker F n t s} {s | Blocker G n t s} := by
  apply Set.disjoint_left.mpr
  intro s hs hg
  exact Set.disjoint_left.mp h hs.2.2.2.1 hg.2.2.2.1

end ClassicalSchur.TwoSidedBlockers
