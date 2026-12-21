/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalHighLow546

/-! Geometric fiber bounds for high-site blockers. -/

namespace ClassicalSchur.TerminalGeometric546
open Finset

/-- High sites capable of producing both high values for the low site `c`. -/
def doubleFiber (H : Finset ℕ) (c : ℕ) : Finset ℕ :=
  H ∩ Icc (274 + c) (545 - c)

/-- High sites capable of producing at least one high value for `c ≥ 136`. -/
def singleFiber (H : Finset ℕ) (c : ℕ) : Finset ℕ :=
  H ∩ (Icc 274 (545 - c) ∪ Icc (274 + c) 545)

/-- If both the sum and difference land high, their site lies in the double fiber. -/
theorem mem_doubleFiber {H : Finset ℕ} {a c : ℕ} (ha : a ∈ H)
    (hs : a + c ≤ 545) (hd : 274 ≤ a - c) : a ∈ doubleFiber H c := by
  apply mem_inter.mpr
  refine ⟨ha, mem_Icc.mpr ⟨?_, ?_⟩⟩ <;> omega

/-- A high sum or difference arises from a site in the single fiber. -/
theorem mem_singleFiber {H : Finset ℕ} {a c : ℕ} (ha : a ∈ H)
    (haHigh : 274 ≤ a ∧ a ≤ 545)
    (hv : (274 ≤ a + c ∧ a + c ≤ 545) ∨
      (274 ≤ a - c ∧ a - c ≤ 545)) : a ∈ singleFiber H c := by
  apply mem_inter.mpr
  refine ⟨ha, ?_⟩
  rcases hv with hs | hd
  · exact mem_union_left _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩)

/-- For small `c`, at most `272 - 2*c` high sites produce both values. -/
theorem doubleFiber_card (H : Finset ℕ) {c : ℕ} (hc : c ≤ 135) :
    (doubleFiber H c).card ≤ min H.card (272 - 2*c) := by
  apply le_min
  · exact card_le_card (inter_subset_left)
  · have hi : (Icc (274+c) (545-c)).card = 272 - 2*c := by
      simp only [Nat.card_Icc]
      omega
    exact (card_le_card inter_subset_right).trans_eq hi

/-- For large `c`, at most `2*(272-c)` high sites produce any value. -/
theorem singleFiber_card (H : Finset ℕ) {c : ℕ} (hc : c ≤ 272) :
    (singleFiber H c).card ≤ min H.card (2*(272-c)) := by
  apply le_min
  · exact card_le_card inter_subset_left
  · have hi : (Icc (274 : ℕ) (545-c)).card = 272-c := by
      simp only [Nat.card_Icc]
      omega
    have hj : (Icc (274+c) (545 : ℕ)).card = 272-c := by
      simp only [Nat.card_Icc]
      omega
    have hs : (singleFiber H c).card ≤
        (Icc (274 : ℕ) (545-c) ∪ Icc (274+c) 545).card :=
      card_le_card inter_subset_right
    have hu := card_union_le (Icc (274 : ℕ) (545-c)) (Icc (274+c) 545)
    change (singleFiber H c).card ≤ _
    omega

/-- Deficit contributed by a small low site. -/
theorem doubleFiber_deficit (H : Finset ℕ) {c : ℕ} (hc : c ≤ 135) :
    (doubleFiber H c).card + (H.card - (272 - 2*c)) ≤ H.card := by
  have h := doubleFiber_card H hc
  omega

/-- Deficit contributed by a large low site. -/
theorem singleFiber_deficit (H : Finset ℕ) {c : ℕ} (hc : c ≤ 272) :
    (singleFiber H c).card + (H.card - 2*(272-c)) ≤ H.card := by
  have h := singleFiber_card H hc
  omega

/-- Small-site deficits add over any finite collection of low sites. -/
theorem doubleFibers_deficit (H C : Finset ℕ) :
    (∑ c ∈ C.filter (· ≤ 135), (doubleFiber H c).card) +
      (∑ c ∈ C.filter (· ≤ 135), (H.card - (272 - 2*c))) ≤
        (C.filter (· ≤ 135)).card * H.card := by
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _c ∈ C.filter (· ≤ 135), H.card := by
      apply sum_le_sum
      intro c hc
      exact doubleFiber_deficit H (mem_filter.mp hc).2
    _ = _ := by simp

/-- Large-site deficits add over low sites in the stated numeric interval. -/
theorem singleFibers_deficit (H C : Finset ℕ) :
    (∑ c ∈ C.filter (fun c => 136 ≤ c ∧ c ≤ 272), (singleFiber H c).card) +
      (∑ c ∈ C.filter (fun c => 136 ≤ c ∧ c ≤ 272), (H.card - 2*(272-c))) ≤
        (C.filter (fun c => 136 ≤ c ∧ c ≤ 272)).card * H.card := by
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _c ∈ C.filter (fun c => 136 ≤ c ∧ c ≤ 272), H.card := by
      apply sum_le_sum
      intro c hc
      exact singleFiber_deficit H (mem_filter.mp hc).2.2
    _ = _ := by simp

/-- Indexed pairs whose high site can contribute two blockers. -/
def doublePairs (H C : Finset ℕ) : Finset (ℕ × ℕ) :=
  (C.filter (· ≤ 135)).biUnion fun c => (doubleFiber H c).image fun a => (a,c)

/-- Indexed pairs whose high site can contribute a blocker for a large low site. -/
def singlePairs (H C : Finset ℕ) : Finset (ℕ × ℕ) :=
  (C.filter (fun c => 136 ≤ c ∧ c ≤ 272)).biUnion fun c =>
    (singleFiber H c).image fun a => (a,c)

theorem mem_doublePairs {H C : Finset ℕ} {a c : ℕ} (ha : a ∈ H) (hc : c ∈ C)
    (hcsmall : c ≤ 135) (hs : a + c ≤ 545) (hd : 274 ≤ a - c) :
    (a,c) ∈ doublePairs H C := by
  apply mem_biUnion.mpr
  exact ⟨c, mem_filter.mpr ⟨hc,hcsmall⟩,
    mem_image.mpr ⟨a,mem_doubleFiber ha hs hd,rfl⟩⟩

theorem mem_singlePairs {H C : Finset ℕ} {a c : ℕ} (ha : a ∈ H) (hc : c ∈ C)
    (hcLarge : 136 ≤ c ∧ c ≤ 272) (haHigh : 274 ≤ a ∧ a ≤ 545)
    (hv : (274 ≤ a+c ∧ a+c ≤ 545) ∨ (274 ≤ a-c ∧ a-c ≤ 545)) :
    (a,c) ∈ singlePairs H C := by
  apply mem_biUnion.mpr
  exact ⟨c, mem_filter.mpr ⟨hc,hcLarge⟩,
    mem_image.mpr ⟨a,mem_singleFiber ha haHigh hv,rfl⟩⟩

theorem doublePairs_card_deficit (H C : Finset ℕ) :
    (doublePairs H C).card +
      (∑ c ∈ C.filter (· ≤ 135), (H.card - (272 - 2*c))) ≤
        (C.filter (· ≤ 135)).card * H.card := by
  have hb : (doublePairs H C).card ≤
      ∑ c ∈ C.filter (· ≤ 135), (doubleFiber H c).card := by
    refine card_biUnion_le.trans ?_
    apply sum_le_sum
    intro c hc
    exact card_image_le
  have hd := doubleFibers_deficit H C
  omega

theorem singlePairs_card_deficit (H C : Finset ℕ) :
    (singlePairs H C).card +
      (∑ c ∈ C.filter (fun c => 136 ≤ c ∧ c ≤ 272), (H.card - 2*(272-c))) ≤
        (C.filter (fun c => 136 ≤ c ∧ c ≤ 272)).card * H.card := by
  have hb : (singlePairs H C).card ≤
      ∑ c ∈ C.filter (fun c => 136 ≤ c ∧ c ≤ 272), (singleFiber H c).card := by
    refine card_biUnion_le.trans ?_
    apply sum_le_sum
    intro c hc
    exact card_image_le
  have hd := singleFibers_deficit H C
  omega

end ClassicalSchur.TerminalGeometric546
