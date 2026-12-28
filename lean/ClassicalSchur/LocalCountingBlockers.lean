/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Basic

/-! Disjoint Schur insertion blockers force distinct changes.
The blocker representation and packing argument are adapted from the private
library's EjectionConstraints module. -/

namespace ClassicalSchur

/-- `a = b` represents a singleton support. The last alternative accounts
for the repeated inserted summand `x + x = a`. -/
def InsertionBlocker (x a b : ℕ) : Prop :=
  a + b = x ∨ a + x = b ∨ b + x = a ∨ (a = b ∧ x + x = a)

/-- A final sumfree class containing `x` cannot retain a whole blocker. -/
theorem insertionBlocker_forces_ejection {B : Finset ℕ} {x a b : ℕ}
    (hB : SumFree (B : Set ℕ)) (hx : x ∈ B) (h : InsertionBlocker x a b) :
    a ∉ B ∨ b ∉ B := by
  by_cases ha : a ∈ B
  · right
    intro hb
    rcases h with h | h | h | ⟨_, h⟩
    · exact hB a ha b hb (by simpa only [h, Finset.mem_coe] using hx)
    · exact hB a ha x hx (by simpa only [h, Finset.mem_coe] using hb)
    · exact hB b hb x hx (by simpa only [h, Finset.mem_coe] using ha)
    · exact hB x hx x hx (by simpa only [h, Finset.mem_coe] using ha)
  · exact Or.inl ha

/-- A certificate of `m` disjoint old supports blocking insertion of `x`.
There is no restriction on overlap within one support, so doubles are kept. -/
structure InsertionPacking (A : Finset ℕ) (x m : ℕ) where
  left : Fin m → ℕ
  right : Fin m → ℕ
  left_mem : ∀ t, left t ∈ A
  right_mem : ∀ t, right t ∈ A
  blocks : ∀ t, InsertionBlocker x (left t) (right t)
  separated : ∀ s t, s ≠ t →
    left s ≠ left t ∧ left s ≠ right t ∧
    right s ≠ left t ∧ right s ≠ right t

/-- Every disjoint support charges a different old point outside the final
class. Extra arrivals in the final class do not weaken this lower bound. -/
theorem InsertionPacking.card_le_sdiff {A B : Finset ℕ} {x m : ℕ}
    (p : InsertionPacking A x m) (hB : SumFree (B : Set ℕ)) (hx : x ∈ B) :
    m ≤ (A \ B).card := by
  classical
  have hchoose : ∀ t : Fin m, ∃ v ∈ A \ B, v = p.left t ∨ v = p.right t := by
    intro t
    rcases insertionBlocker_forces_ejection hB hx (p.blocks t) with hl | hr
    · exact ⟨p.left t, Finset.mem_sdiff.mpr ⟨p.left_mem t, hl⟩, Or.inl rfl⟩
    · exact ⟨p.right t, Finset.mem_sdiff.mpr ⟨p.right_mem t, hr⟩, Or.inr rfl⟩
  choose f hfmem hfside using hchoose
  have hinj : Function.Injective f := by
    intro s t hst
    by_contra hne
    obtain ⟨hll, hlr, hrl, hrr⟩ := p.separated s t hne
    rcases hfside s with hs | hs <;> rcases hfside t with ht | ht
    · exact hll (hs.symm.trans (hst.trans ht))
    · exact hlr (hs.symm.trans (hst.trans ht))
    · exact hrl (hs.symm.trans (hst.trans ht))
    · exact hrr (hs.symm.trans (hst.trans ht))
  have hcard : (Finset.univ : Finset (Fin m)).card ≤ (A \ B).card := by
    apply Finset.card_le_card_of_injOn f
    · intro t _
      exact hfmem t
    · intro s _ t _ hst
      exact hinj hst
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

/-- A packed collection of disjoint blockers forces that many ejections,
plus the newly changed site. -/
theorem InsertionPacking.edits_lower_bound {x m : ℕ} {A B changed : Finset ℕ}
    (p : InsertionPacking A x m) (hB : SumFree (B : Set ℕ))
    (hnew : x ∉ A) (hx : x ∈ B) (hin : x ∈ changed) (hout : A \ B ⊆ changed) :
    m + 1 ≤ changed.card := by
  have hsub : insert x (A \ B) ⊆ changed := Finset.insert_subset hin hout
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h => hnew (Finset.mem_sdiff.mp h).1)] at hcard
  exact (Nat.succ_le_succ (p.card_le_sdiff hB hx)).trans hcard

/-- On any finite domain, an actual recolouring to a sum-free destination
class pays one change for the insertion and one per disjoint blocker. -/
theorem disjoint_blocker_hamming_bound {C : Type*} [DecidableEq C]
    (S : Finset ℕ) (w v : ℕ → C) (i m : ℕ)
    (hi : i ∈ S) (hchange : v i ≠ w i)
    (pack : InsertionPacking (S.filter fun x => w x = v i) i m)
    (hproper : SumFree ((S.filter fun x => v x = v i : Finset ℕ) : Set ℕ)) :
    m + 1 ≤ (S.filter fun x => v x ≠ w x).card := by
  classical
  apply pack.edits_lower_bound hproper
  · simp [Ne.symm hchange]
  · simp [hi]
  · simp [hi, hchange]
  · intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hx
    simp only [Finset.mem_filter]
    refine ⟨hx.1.1, ?_⟩
    intro eq
    apply hx.2
    exact ⟨hx.1.1, eq.trans hx.1.2⟩

/-- If the number of disjoint blockers reaches the radius, the proposed
change cannot occur in a proper word within that radius. -/
theorem disjoint_blocker_excludes {C : Type*} [DecidableEq C]
    (S : Finset ℕ) (w v : ℕ → C) (i m R : ℕ)
    (hi : i ∈ S) (hchange : v i ≠ w i)
    (pack : InsertionPacking (S.filter fun x => w x = v i) i m)
    (hproper : SumFree ((S.filter fun x => v x = v i : Finset ℕ) : Set ℕ))
    (hm : R ≤ m) :
    ¬ (S.filter fun x => v x ≠ w x).card ≤ R := by
  have h := disjoint_blocker_hamming_bound S w v i m hi hchange pack hproper
  omega

/-- The two disjoint supports {7,3} and {5,1} block inserting 4. -/
example : Nonempty (InsertionPacking {1, 3, 5, 7} 4 2) :=
  ⟨⟨![7, 5], ![3, 1], by decide, by decide,
    by intro t; fin_cases t <;> simp [InsertionBlocker], by decide⟩⟩

/-- A single site 12 blocks inserting 6 because 6 + 6 = 12. -/
example : Nonempty (InsertionPacking {12} 6 1) :=
  ⟨⟨![12], ![12], by decide, by decide,
    by intro t; fin_cases t; simp [InsertionBlocker], by decide⟩⟩

end ClassicalSchur
