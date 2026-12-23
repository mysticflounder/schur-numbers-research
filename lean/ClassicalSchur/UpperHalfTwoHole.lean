/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TwoSidedBlockers

/-! Exact interaction of two upper-half holes in a partial Schur coloring. -/

namespace ClassicalSchur.UpperHalfTwoHole

open ClassicalSchur ClassicalSchur.TwoSidedBlockers

variable {C : Type*} [DecidableEq C]

def LegalAt (F : C → Set ℕ) (site : ℕ) (color : C) : Prop :=
  SumFree (insert site (F color))

def LegalColors (F : C → Set ℕ) (site : ℕ) : Set C :=
  {color | LegalAt F site color}

private theorem sumFree_mono {S T : Set ℕ} (hST : S ⊆ T) (hT : SumFree T) : SumFree S := by
  intro x hx y hy hz
  exact hT x (hST hx) y (hST hy) (hST hz)

/-- In the upper half, the only new triple using both holes is
`u + (v-u) = v`. -/
theorem sumFree_two_insert_iff {n : ℕ} {S : Set ℕ} {u v : ℕ}
    (hbound : ∀ x ∈ S, x ≤ 2 * n + 1) (hu : u ∉ S) (hnu : n < u) (huv : u < v) (hvN : v ≤ 2 * n + 1) :
    SumFree (insert v (insert u S)) ↔
      SumFree (insert u S) ∧ SumFree (insert v S) ∧ v - u ∉ S := by
  have heq : gap u v = v - u := by unfold gap; omega
  constructor
  · intro h
    refine ⟨sumFree_mono (Set.subset_insert _ _) h,
      sumFree_mono (Set.insert_subset_insert (Set.subset_insert _ _)) h, ?_⟩
    intro hgap
    apply h u (Or.inr (Or.inl rfl)) (v-u) (Or.inr (Or.inr hgap))
    rw [show u + (v-u) = v by omega]
    exact Or.inl rfl
  · rintro ⟨huS, hvS, hgap⟩
    by_contra hbad
    have hwindow : ∀ s ∈ ({u} : Set ℕ), InWindow n s ∧ s ≠ v ∧ s ∉ S := by
      intro s hs
      obtain rfl := Set.mem_singleton_iff.mp hs
      exact ⟨⟨hnu, by omega⟩, by omega, hu⟩
    have hUnion : S ∪ {u} = insert u S := by ext x; simp
    have hgood : SumFree (S ∪ {u}) := hUnion.symm ▸ huS
    have hblocked := (blocked_iff (T := {u}) (show InWindow n v from ⟨by omega, hvN⟩)
      hbound hwindow hvS hgood).mp (by simpa only [hUnion] using hbad)
    obtain ⟨s, hs, hb⟩ := hblocked
    obtain rfl := Set.mem_singleton_iff.mp hs
    exact hgap (heq ▸ hb.2.2.2.1)

theorem no_joint_fill_iff_singleton {F : C → Set ℕ} {u v : ℕ}
    (hU : (LegalColors F u).Nonempty) (hV : (LegalColors F v).Nonempty) :
    (∀ a ∈ LegalColors F u, ∀ b ∈ LegalColors F v,
      ¬ (a ≠ b ∨ v - u ∉ F a)) ↔
      ∃ c, LegalColors F u = {c} ∧ LegalColors F v = {c} ∧ v - u ∈ F c := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hU
    obtain ⟨b, hb⟩ := hV
    have hab : a = b := by
      by_contra hne
      exact (h a ha b hb) (Or.inl hne)
    subst b
    have hgap : v - u ∈ F a := by
      by_contra hnot
      exact (h a ha a hb) (Or.inr hnot)
    refine ⟨a, ?_, ?_, hgap⟩
    · ext c
      constructor
      · intro hc
        have hac : c = a := by
          by_contra hne
          exact (h c hc a hb) (Or.inl hne)
        simp [hac]
      · intro hc
        simp only [Set.mem_singleton_iff] at hc
        simpa [hc] using ha
    · ext c
      constructor
      · intro hc
        have hca : c = a := by
          by_contra hca
          exact (h a ha c hc) (Or.inl (fun hac => hca hac.symm))
        simp [hca]
      · intro hc
        simp only [Set.mem_singleton_iff] at hc
        simpa [hc] using hb
  · rintro ⟨c, hUc, hVc, hgap⟩ a ha b hb hbad
    have hac : a = c := by simpa [hUc] using ha
    have hbc : b = c := by simpa [hVc] using hb
    rcases hbad with hne | hnot
    · exact hne (hac.trans hbc.symm)
    · exact hnot (by simpa [hac] using hgap)

end ClassicalSchur.UpperHalfTwoHole
