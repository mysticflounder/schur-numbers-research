import Mathlib

/-! Subset-sum weights for the seven-colour split construction. -/

namespace ClassicalSchur.SevenSplitWeights
open Finset

def labels (k : Nat) : Finset Nat := insert 182 (Icc (146-k) 145)
def pairs (k : Nat) : Finset (Nat × Nat) :=
  ((labels k) ×ˢ (labels k)).filter fun p => p.1 ≤ p.2 ∧ p ≠ (182,182)
def target (p q : Nat) : Nat := min (p+q) (546-(p+q))
def weight (k r : Nat) : Nat := ((pairs k).filter fun p => target p.1 p.2 = r).card

/-- If each new weight is at most one more than the sum of its predecessors,
all integers through the total are obtainable as subset sums. -/
theorem contiguous_subset_sums (w : Nat → Nat) (n : Nat)
    (hg : ∀ j < n, w j ≤ 1 + ∑ i ∈ range j, w i) :
    ∀ b ≤ ∑ i ∈ range n, w i, ∃ R : Finset Nat, R ⊆ range n ∧ ∑ i ∈ R, w i = b := by
  induction n with
  | zero =>
    intro b hb
    have : b = 0 := by simpa using hb
    subst b
    exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    have hgn : ∀ j < n, w j ≤ 1 + ∑ i ∈ range j, w i := fun j hj => hg j (by omega)
    have hnew := hg n (by omega)
    intro b hb
    rw [sum_range_succ] at hb
    by_cases hsmall : b ≤ ∑ i ∈ range n, w i
    · obtain ⟨R, hR, hsum⟩ := ih hgn b hsmall
      exact ⟨R, hR.trans (range_mono (by omega)), hsum⟩
    · have hwb : w n ≤ b := by omega
      have hremaining : b - w n ≤ ∑ i ∈ range n, w i := by omega
      obtain ⟨R, hR, hsum⟩ := ih hgn (b-w n) hremaining
      have hnR : n ∉ R := by
        intro hm
        have := mem_range.mp (hR hm)
        omega
      refine ⟨insert n R, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact mem_range.mpr (by omega)
        · exact mem_range.mpr (by have := mem_range.mp (hR hi); omega)
      · rw [sum_insert hnR, hsum]
        omega
def checkWeights : Nat → List Nat → Bool
  | _, [] => true
  | total, v :: vs => decide (v ≤ total + 1) && checkWeights (total + v) vs

theorem checkWeights_sound (vs : List Nat) (total : Nat)
    (h : checkWeights total vs = true) :
    ∀ j, (hj : j < vs.length) → vs[j] ≤ 1 + total + (vs.take j).sum := by
  induction vs generalizing total with
  | nil => simp
  | cons v vs ih =>
    simp only [checkWeights, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj
    cases j with
    | zero => simpa [Nat.add_comm] using h.1
    | succ j =>
      have hj' : j < vs.length := by simp at hj; omega
      have h' := ih (total + v) h.2 j hj'
      simpa [List.take_succ_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

def weightList (k : Nat) : List Nat := (List.range 55).map fun i => weight k (219+i)

private theorem list_sum_range (w : Nat → Nat) (n : Nat) :
    ((List.range n).map w).sum = ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem checkWeights_growth (k : Nat) (h : checkWeights 0 (weightList k) = true) :
    ∀ j < 55, weight k (219+j) ≤ 1 + ∑ i ∈ range j, weight k (219+i) := by
  intro j hj
  have h' := checkWeights_sound (weightList k) 0 h j (by simpa [weightList] using hj)
  simp only [weightList, List.getElem_map, List.getElem_range, Nat.add_zero] at h'
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega : j ≤ 55),
    list_sum_range] at h'
  exact h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight_checks (k : Nat) (hk : k ≤ 36) :
    checkWeights 0 (weightList k) = true ∧
    (weightList k).sum = (k+1)*(k+2)/2 - 1 ∧
    (pairs k).card = (k+1)*(k+2)/2 - 1 := by
  interval_cases k <;> decide +kernel

theorem pairs_card (k : Nat) (hk : k ≤ 36) :
    (pairs k).card = (k+1)*(k+2)/2 - 1 := (weight_checks k hk).2.2

theorem subset_weights (k b : Nat) (hk : k ≤ 36)
    (hb : b ≤ (k+1)*(k+2)/2 - 1) :
    ∃ R : Finset Nat, R ⊆ Icc 219 273 ∧ ∑ r ∈ R, weight k r = b := by
  have htotal : (∑ i ∈ range 55, weight k (219+i)) = (k+1)*(k+2)/2 - 1 := by
    simpa [weightList, list_sum_range] using (weight_checks k hk).2.1
  obtain ⟨R, hR, hsum⟩ := contiguous_subset_sums (fun i => weight k (219+i)) 55
    (checkWeights_growth k (weight_checks k hk).1) b (by omega)
  refine ⟨R.image (fun i => 219+i), ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    have hi' := mem_range.mp (hR hi)
    exact mem_Icc.mpr (by omega)
  · rw [sum_image]
    · exact hsum
    · intro a ha b hb hab
      change 219 + a = 219 + b at hab
      exact Nat.add_left_cancel hab

end ClassicalSchur.SevenSplitWeights
