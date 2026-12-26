/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Coverage
import ClassicalSchur.TerminalHigh546

/-!
# Odd-member bound for a size-26 terminal set

The set `A` omits the endpoint 546.
-/

namespace ClassicalSchur.Upper26Parity
open Finset TerminalTokens546 TerminalInequality546 Upper26Coverage

private theorem swap {M : Type*} [AddCommMonoid M] (A : Finset ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), f p =
      ∑ p ∈ ltPairs A, f (p.2, p.1) := by
  refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [ltPairs, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · rintro ⟨a, b⟩ hp
    refine ⟨(b, a), ?_, rfl⟩
    simp only [ltPairs, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · intro p _
    rfl

/-- Odd coverage with losses for out-of-range sums retained. -/
theorem parity_bound {A : Finset ℕ} (hcard : A.card = 25)
    (hmem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273)
    (htokens : ∀ w : ℕ → ℕ, (∑ z ∈ (Icc 1 545).erase 273, w z) +
        ∑ z ∈ Icc 1 545, (lowRep A z - 1) * w z ≤
      (∑ x ∈ A, w x) + (∑ x ∈ A, w (546 - x)) +
      (∑ x ∈ A.filter (fun x => x % 2 = 0), w (x / 2)) +
      (∑ p ∈ ltPairs A, w (p.2 - p.1)) +
      (∑ p ∈ lowPairs A, w (p.1 + p.2)) +
      ∑ p ∈ highPairs A, w (p.1 + p.2)) :
    272 + ∑ p ∈ spillPairs A, (p.1 + p.2) % 2 ≤
      (∑ x ∈ A, x % 2) + 25 +
        2 * ((∑ x ∈ A, x % 2) * ∑ x ∈ A, (1 - x % 2)) := by
  have h0 := basic_of_tokens (fun z => z % 2) (htokens _)
  have ht : target (fun z => z % 2) = 272 := by decide +kernel
  have h1 : ∑ x ∈ A, single (fun z => z % 2) x ≤ ∑ x ∈ A, (x % 2 + 1) := by
    refine sum_le_sum fun x hx => ?_
    have := hmem x hx
    simp only [single]
    split <;> split <;> omega
  have h2 : ∑ p ∈ ltPairs A, ((p.2 - p.1) % 2 + (p.1 + p.2) % 2) ≤
      2 * ∑ p ∈ ltPairs A, (p.1 % 2 * (1 - p.2 % 2) + (1 - p.1 % 2) * (p.2 % 2)) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp := (mem_filter.mp hp).2
    rcases Nat.mod_two_eq_zero_or_one p.1 with a | a <;>
      rcases Nat.mod_two_eq_zero_or_one p.2 with b | b <;> rw [a, b] <;> omega
  have h3 : ∑ p ∈ ltPairs A, (p.1 % 2 * (1 - p.2 % 2) + (1 - p.1 % 2) * (p.2 % 2)) ≤
      (∑ x ∈ A, x % 2) * ∑ x ∈ A, (1 - x % 2) := by
    rw [sum_mul_sum, ← sum_product', sum_add_distrib]
    have e : ∑ p ∈ ltPairs A, (1 - p.1 % 2) * (p.2 % 2) =
        ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), p.1 % 2 * (1 - p.2 % 2) := by
      rw [swap]
      exact sum_congr rfl fun p _ => mul_comm _ _
    rw [e, ltPairs, ← sum_union]
    · refine sum_le_sum_of_subset ?_
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    · rw [disjoint_left]
      intro p hp hq
      simp only [mem_filter] at hp hq
      omega
  rw [sum_add_distrib, ← card_eq_sum_ones, hcard] at h1
  rw [ht] at h0
  have h5 := h0.trans (add_le_add h1 (h2.trans (Nat.mul_le_mul_left 2 h3)))
  omega

/-- At least seven of the 25 members preceding 546 are odd. -/
theorem odd_count {A : Finset ℕ} (hcard : A.card = 25)
    (hmem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273)
    (htokens : ∀ w : ℕ → ℕ, (∑ z ∈ (Icc 1 545).erase 273, w z) +
        ∑ z ∈ Icc 1 545, (lowRep A z - 1) * w z ≤
      (∑ x ∈ A, w x) + (∑ x ∈ A, w (546 - x)) +
      (∑ x ∈ A.filter (fun x => x % 2 = 0), w (x / 2)) +
      (∑ p ∈ ltPairs A, w (p.2 - p.1)) +
      (∑ p ∈ lowPairs A, w (p.1 + p.2)) +
      ∑ p ∈ highPairs A, w (p.1 + p.2)) : 7 ≤ ∑ x ∈ A, x % 2 := by
  have h5 := parity_bound hcard hmem htokens
  have h4 : ∑ x ∈ A, x % 2 + ∑ x ∈ A, (1 - x % 2) = 25 := by
    rw [← sum_add_distrib, ← hcard, card_eq_sum_ones]
    exact sum_congr rfl fun x _ => by omega
  by_contra hc
  generalize ∑ x ∈ A, x % 2 = o at *
  generalize ∑ x ∈ A, (1 - x % 2) = e at *
  have he : e = 25 - o := by omega
  subst he
  have ho : o < 7 := by omega
  interval_cases o <;> omega

/-- Each odd-even pair of high members contributes an odd out-of-range sum. -/
theorem spill_odd (A : Finset ℕ) :
    (∑ x ∈ A.filter (fun x => 273 < x), x % 2) *
      (∑ x ∈ A.filter (fun x => 273 < x), (1 - x % 2)) ≤
    ∑ p ∈ spillPairs A, (p.1 + p.2) % 2 := by
  let H := A.filter (fun x => 273 < x)
  have e1 : (∑ x ∈ H, x % 2) * (∑ x ∈ H, (1 - x % 2)) =
      ∑ p ∈ ltPairs H, (p.1 % 2 * (1 - p.2 % 2) + (1 - p.1 % 2) * (p.2 % 2)) := by
    rw [sum_mul_sum, ← sum_product', sum_add_distrib]
    have e : ∑ p ∈ ltPairs H, (1 - p.1 % 2) * (p.2 % 2) =
        ∑ p ∈ (H ×ˢ H).filter (fun p => p.2 < p.1), p.1 % 2 * (1 - p.2 % 2) := by
      rw [swap]
      exact sum_congr rfl fun p _ => mul_comm _ _
    rw [e, ltPairs, ← sum_union]
    · symm
      apply sum_subset
      · intro p hp
        simp only [mem_union, mem_filter] at hp
        exact hp.elim (fun h => h.1) (fun h => h.1)
      · intro p hp hnot
        have h1 : ¬ p.1 < p.2 := fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hp, h⟩))
        have h2 : ¬ p.2 < p.1 := fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hp, h⟩))
        have eq : p.1 = p.2 := by omega
        rw [eq]
        rcases Nat.mod_two_eq_zero_or_one p.2 with h | h <;> rw [h] <;> simp
    · rw [disjoint_left]
      intro p hp hq
      simp only [mem_filter] at hp hq
      omega
  change (∑ x ∈ H, x % 2) * (∑ x ∈ H, (1 - x % 2)) ≤ _
  rw [e1]
  calc
    _ = ∑ p ∈ ltPairs H, (p.1 + p.2) % 2 := by
      refine sum_congr rfl fun p _ => ?_
      rcases Nat.mod_two_eq_zero_or_one p.1 with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one p.2 with b | b <;>
        simp [Nat.add_mod, a, b]
    _ ≤ ∑ p ∈ spillPairs A, (p.1 + p.2) % 2 := by
      apply sum_le_sum_of_subset
      intro p hp
      simp only [ltPairs, spillPairs, mem_filter, mem_product] at hp ⊢
      simp only [H, mem_filter] at hp
      exact ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2⟩, by omega⟩

/-- If there are seven odd members in all and fifteen high members,
every high member is even. -/
theorem high_even_of_seven_odd {A : Finset ℕ} (hcard : A.card = 25)
    (hmem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273)
    (htokens : ∀ w : ℕ → ℕ, (∑ z ∈ (Icc 1 545).erase 273, w z) +
        ∑ z ∈ Icc 1 545, (lowRep A z - 1) * w z ≤
      (∑ x ∈ A, w x) + (∑ x ∈ A, w (546 - x)) +
      (∑ x ∈ A.filter (fun x => x % 2 = 0), w (x / 2)) +
      (∑ p ∈ ltPairs A, w (p.2 - p.1)) +
      (∑ p ∈ lowPairs A, w (p.1 + p.2)) +
      ∑ p ∈ highPairs A, w (p.1 + p.2)) (hodd : ∑ x ∈ A, x % 2 = 7)
    (hhigh : (A.filter (fun x => 273 < x)).card = 15) :
    ∑ x ∈ A.filter (fun x => 273 < x), x % 2 = 0 := by
  have h5 := parity_bound hcard hmem htokens
  have h4 : ∑ x ∈ A, x % 2 + ∑ x ∈ A, (1 - x % 2) = 25 := by
    rw [← sum_add_distrib, ← hcard, card_eq_sum_ones]
    exact sum_congr rfl fun x _ => by omega
  let H := A.filter (fun x => 273 < x)
  have hH : H ⊆ A := filter_subset _ _
  have hu : (∑ x ∈ H, x % 2) ≤ 7 := by
    rw [← hodd]
    exact sum_le_sum_of_subset hH
  have hv : (∑ x ∈ H, x % 2) + ∑ x ∈ H, (1 - x % 2) = 15 := by
    rw [← sum_add_distrib, ← hhigh, card_eq_sum_ones]
    exact sum_congr rfl fun x _ => by omega
  have hspill := spill_odd A
  rw [hodd] at h4 h5
  have he : (∑ x ∈ A, (1 - x % 2)) = 18 := by omega
  rw [he] at h5
  have huBound : (∑ x ∈ H, x % 2) * (∑ x ∈ H, (1 - x % 2)) ≤ 12 := by
    change (∑ x ∈ H, x % 2) * (∑ x ∈ H, (1 - x % 2)) ≤ _ at hspill
    omega
  generalize ∑ x ∈ H, x % 2 = u at *
  generalize ∑ x ∈ H, (1 - x % 2) = v at *
  have v_eq : v = 15 - u := by omega
  subst v
  interval_cases u <;> omega

/-- A sum-free covered set containing 546 has at least seven odd members
other than the endpoint. The cover hypothesis follows from maximality. -/
theorem odd_count_of_covered (B : Finset ℕ) (hcard : B.card = 26)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (h546 : 546 ∈ B)
    (hfree : ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) :
    7 ≤ ∑ x ∈ B.erase 546, x % 2 := by
  have h273 : 273 ∉ B := by
    intro hm
    exact hfree 273 hm 273 hm (by simpa using h546)
  apply odd_count
  · rw [card_erase_of_mem h546, hcard]
  · intro x hx
    have h := mem_erase.mp hx
    have hb := hB x h.2
    exact ⟨hb.1, by omega, fun e => h273 (e ▸ h.2)⟩
  · exact fun w => TerminalTokens546.cover w B hB h273 hcover

/-- Every inclusion-maximal sum-free 26-member set containing 546 has at
least seven odd members apart from the endpoint. -/
theorem odd_count_of_maximal {B : Finset ℕ} (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B) :
    7 ≤ ∑ x ∈ B.erase 546, x % 2 := by
  apply odd_count_of_covered B hcard (fun x hx => mem_Icc.mp (hm.1.1 hx)) h546 hm.1.2
  intro z hl hu
  refine (TerminalInsert546.coverage B (fun x hx => mem_Icc.mp (hm.1.1 hx)) hm.1.2 z hl hu).resolve_left ?_
  intro hz
  obtain ⟨hi, hn, hs⟩ := TerminalInsert546.mem_free.mp hz
  have sub : insert z B ⊆ B := hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B)
  exact hn (sub (mem_insert_self _ _))

/-- Parity split of the low and high sets in the exceptional case. -/
theorem seven_odd_fifteen_high_split {A : Finset ℕ} (hcard : A.card = 25)
    (hmem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273)
    (htokens : ∀ w : ℕ → ℕ, (∑ z ∈ (Icc 1 545).erase 273, w z) +
        ∑ z ∈ Icc 1 545, (lowRep A z - 1) * w z ≤
      (∑ x ∈ A, w x) + (∑ x ∈ A, w (546 - x)) +
      (∑ x ∈ A.filter (fun x => x % 2 = 0), w (x / 2)) +
      (∑ p ∈ ltPairs A, w (p.2 - p.1)) +
      (∑ p ∈ lowPairs A, w (p.1 + p.2)) +
      ∑ p ∈ highPairs A, w (p.1 + p.2)) (hodd : ∑ x ∈ A, x % 2 = 7)
    (hhigh : (A.filter (fun x => 273 < x)).card = 15) :
    ((A.filter fun x => x < 273).filter fun x => x % 2 = 0).card = 3 ∧
    ((A.filter fun x => x < 273).filter fun x => x % 2 = 1).card = 7 ∧
    ∀ x ∈ A.filter (fun x => 273 < x), x % 2 = 0 := by
  let L := A.filter fun x => x < 273
  let H := A.filter fun x => 273 < x
  have hH0 : ∑ x ∈ H, x % 2 = 0 :=
    high_even_of_seven_odd hcard hmem htokens hodd hhigh
  have hHeven : ∀ x ∈ H, x % 2 = 0 := by
    intro x hx
    have h := single_le_sum (s := H) (f := fun n => n % 2) (fun _ _ => Nat.zero_le _) hx
    omega
  have hpartition : L.card + H.card = A.card := by
    have hs := card_filter_add_card_filter_not (s := A) (fun x => x < 273)
    have eq : A.filter (fun x => ¬ x < 273) = H := by
      ext x
      simp only [H, mem_filter]
      constructor
      · rintro ⟨ha, hx⟩
        have hm := hmem x ha
        exact ⟨ha, by omega⟩
      · rintro ⟨ha, hx⟩
        exact ⟨ha, by omega⟩
    rw [eq] at hs
    exact hs
  have hH : H.card = 15 := hhigh
  have hL : L.card = 10 := by omega
  have hoddcount : (A.filter fun x => x % 2 = 1).card = 7 := by
    have hs : (A.filter fun x => x % 2 = 1).card = ∑ x ∈ A, x % 2 := by
      rw [card_eq_sum_ones, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    omega
  have hoddsubset : A.filter (fun x => x % 2 = 1) = L.filter (fun x => x % 2 = 1) := by
    ext x
    simp only [L, mem_filter]
    constructor
    · rintro ⟨ha, ho⟩
      refine ⟨⟨ha, ?_⟩, ho⟩
      by_contra hn
      have hm := hmem x ha
      have hx : x ∈ H := mem_filter.mpr ⟨ha, by omega⟩
      have := hHeven x hx
      omega
    · rintro ⟨⟨ha, _⟩, ho⟩
      exact ⟨ha, ho⟩
  rw [hoddsubset] at hoddcount
  have hevenodd : (L.filter fun x => x % 2 = 0).card +
      (L.filter fun x => x % 2 = 1).card = L.card := by
    have hs := card_filter_add_card_filter_not (s := L) (fun x => x % 2 = 0)
    have eq : L.filter (fun x => x % 2 ≠ 0) = L.filter (fun x => x % 2 = 1) := by
      ext x
      simp only [mem_filter]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [eq] at hs
    exact hs
  have heven : (L.filter fun x => x % 2 = 0).card = 3 := by omega
  exact ⟨heven, hoddcount, hHeven⟩

end ClassicalSchur.Upper26Parity
