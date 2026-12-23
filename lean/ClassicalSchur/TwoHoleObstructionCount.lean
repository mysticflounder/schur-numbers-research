/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TwoHoleMinimalObstructions
import ClassicalSchur.UpperHalfTwoHole

/-! The staged count for minimal obstructions to jointly filling two upper-half blanks. -/

namespace ClassicalSchur.TwoSidedBlockers

open scoped BigOperators Classical

variable {C : Type*}

/-- There is an individually legal choice at each target, but no pair can be
inserted. A pair of distinct colors interacts only with the old classes,
while equal colors require the two insertions in that class to be legal. -/
def PairObstruction (F : C → Set ℕ) (u v : ℕ) : Prop :=
  (∀ c, u ∉ F c ∧ v ∉ F c) ∧
  (UpperHalfTwoHole.LegalColors F u).Nonempty ∧
  (UpperHalfTwoHole.LegalColors F v).Nonempty ∧
  ∀ a ∈ UpperHalfTwoHole.LegalColors F u, ∀ b ∈ UpperHalfTwoHole.LegalColors F v,
    ¬ (a ≠ b ∨ a = b ∧ SumFree (insert v (insert u (F a))))

/-- For a fixed gap color, the singleton-list obstruction is precisely the
failure of a joint insertion with both single-site lists nonempty. -/
theorem onlyCommonColor_iff_pairObstruction {F : C → Set ℕ} {I : Set ℕ} {n u v : ℕ}
    {g : C} {S : Assignments C n}
    (hu : InWindow n u) (hv : InWindow n v) (huv : u < v)
    (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1)
    (hu0 : ∀ c, u ∉ F c) (hv0 : ∀ c, v ∉ F c) (hg : v - u ∈ F g)
    (hS : ProperPairExtension F I n u v S) :
    onlyCommonColor F n u v g S ↔ PairObstruction (extended F S) u v := by
  classical
  let E := extended F S
  have heBounds (c : C) : ∀ x ∈ E c, x ≤ 2 * n + 1 := by
    rintro x (hf | ⟨j, hj, rfl⟩)
    · exact hF c x hf
    · exact (hS.1 _ hj).2.1.2
  have heu (c : C) : u ∉ E c := by
    rintro (hf | ⟨j, hj, he⟩)
    · exact hu0 c hf
    · exact (hS.1 _ hj).2.2.1 he.symm
  have hev (c : C) : v ∉ E c := by
    rintro (hf | ⟨j, hj, he⟩)
    · exact hv0 c hf
    · exact (hS.1 _ hj).1.2 he.symm
  have hpair (a b : C) (ha : a ∈ UpperHalfTwoHole.LegalColors E u)
      (hb : b ∈ UpperHalfTwoHole.LegalColors E v) :
      (a ≠ b ∨ a = b ∧ SumFree (insert v (insert u (E a)))) ↔
        (a ≠ b ∨ v - u ∉ E a) := by
    by_cases hab : a = b
    · subst b
      have hclass := UpperHalfTwoHole.sumFree_two_insert_iff (heBounds a) (heu a) hu.1 huv hv.2
      change SumFree (insert u (E a)) at ha
      change SumFree (insert v (E a)) at hb
      change (SumFree (insert v (insert u (E a))) ↔
        SumFree (insert u (E a)) ∧ SumFree (insert v (E a)) ∧ v - u ∉ E a) at hclass
      simpa [ha, hb] using hclass
    · simp [hab]
  have hcommon : onlyCommonColor F n u v g S ↔
      UpperHalfTwoHole.LegalColors E u = {g} ∧ UpperHalfTwoHole.LegalColors E v = {g} := by
    unfold onlyCommonColor keepsColor
    constructor
    · rintro ⟨⟨hgu, hgv⟩, hn⟩
      refine ⟨?_, ?_⟩ <;> ext c <;> rw [Set.mem_singleton_iff]
      · exact ⟨fun hc => not_not.mp (fun hne => (hn c hne).1 hc), fun he => he.symm ▸ hgu⟩
      · exact ⟨fun hc => not_not.mp (fun hne => (hn c hne).2 hc), fun he => he.symm ▸ hgv⟩
    · rintro ⟨hl, hr⟩
      have hleft : ∀ c, c ∈ UpperHalfTwoHole.LegalColors E u ↔ c = g := fun c => by rw [hl, Set.mem_singleton_iff]
      have hright : ∀ c, c ∈ UpperHalfTwoHole.LegalColors E v ↔ c = g := fun c => by rw [hr, Set.mem_singleton_iff]
      exact ⟨⟨(hleft g).mpr rfl, (hright g).mpr rfl⟩, fun c hc =>
        ⟨fun ha => hc ((hleft c).mp ha), fun hb => hc ((hright c).mp hb)⟩⟩
  rw [hcommon]
  constructor
  · rintro ⟨hl, hr⟩
    have hleft : (UpperHalfTwoHole.LegalColors E u).Nonempty := by rw [hl]; exact ⟨g, rfl⟩
    have hright : (UpperHalfTwoHole.LegalColors E v).Nonempty := by rw [hr]; exact ⟨g, rfl⟩
    have hnojoint := (UpperHalfTwoHole.no_joint_fill_iff_singleton hleft hright).mpr
      ⟨g, hl, hr, Or.inl hg⟩
    exact ⟨fun c => ⟨heu c, hev c⟩, hleft, hright,
      fun a ha b hb hp => hnojoint a ha b hb ((hpair a b ha hb).mp hp)⟩
  · rintro ⟨_, hleft, hright, hnojoint⟩
    obtain ⟨c, hl, hr, hc⟩ := (UpperHalfTwoHole.no_joint_fill_iff_singleton hleft hright).mp
      (fun a ha b hb hp => hnojoint a ha b hb ((hpair a b ha hb).mpr hp))
    by_cases hcg : c = g
    · simpa [hcg] using And.intro hl hr
    · exact (Set.disjoint_left.mp (hS.2.2 c g hcg) hc (Or.inl hg)).elim

/-- Minimality among admissible extensions of the original two-blank state. -/
def MinimalPairObstruction (F : C → Set ℕ) (I : Set ℕ) (n u v : ℕ)
    (S : Assignments C n) : Prop :=
  ProperPairExtension F I n u v S ∧ PairObstruction (extended F S) u v ∧
    ∀ T, T ⊂ S → ¬ (ProperPairExtension F I n u v T ∧ PairObstruction (extended F T) u v)

theorem minimalPairObstruction_iff {F : C → Set ℕ} {I : Set ℕ} {n u v : ℕ}
    {g : C} (hu : InWindow n u) (hv : InWindow n v) (huv : u < v)
    (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1)
    (hu0 : ∀ c, u ∉ F c) (hv0 : ∀ c, v ∉ F c) (hg : v - u ∈ F g)
    (S : Assignments C n) :
    MinimalPairObstruction F I n u v S ↔ MinimalCommonColor F I n u v g S := by
  have h (T : Assignments C n) :
      (ProperPairExtension F I n u v T ∧ PairObstruction (extended F T) u v) ↔
        ProperPairExtension F I n u v T ∧ onlyCommonColor F n u v g T :=
    and_congr_right fun hp => (onlyCommonColor_iff_pairObstruction hu hv huv hF hu0 hv0 hg hp).symm
  unfold MinimalPairObstruction MinimalCommonColor
  rw [← and_assoc, ← and_assoc, h S]
  simp only [h]

/-- The exact staged count for two blanks with a fixed color at their gap. -/
theorem card_minimalPairObstructions [Fintype C] {F : C → Set ℕ} {I : Set ℕ} {n u v : ℕ}
    {g : C} (hu : InWindow n u) (hv : InWindow n v) (huv : u < v)
    (hF : ∀ c x, x ∈ F c → x ≤ 2 * n + 1)
    (hu0 : ∀ c, u ∉ F c) (hv0 : ∀ c, v ∉ F c) (hg : v - u ∈ F g) :
    (Finset.univ.filter fun S => MinimalPairObstruction F I n u v S).card =
      ∑ A ∈ leftChoices F I n u v g, ∏ c, (rightChoices F I n u v g A c).card := by
  calc
    _ = (Finset.univ.filter fun S => MinimalCommonColor F I n u v g S).card := by
      congr 1
      ext S
      simp only [Finset.mem_filter, minimalPairObstruction_iff hu hv huv hF hu0 hv0 hg]
    _ = _ := card_minimalCommonColor hu hv hF

end ClassicalSchur.TwoSidedBlockers
