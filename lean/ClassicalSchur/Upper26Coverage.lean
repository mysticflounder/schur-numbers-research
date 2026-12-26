/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalInequality546

/-!
# Weighted coverage without a cardinality restriction

The token-cover hypothesis of `TerminalInequality546.basic` suffices for arbitrary class size.
-/

namespace ClassicalSchur.Upper26Coverage
open Finset TerminalTokens546 TerminalInequality546

theorem basic_of_tokens {A : Finset ℕ} (w : ℕ → ℕ)
    (h : (∑ z ∈ (Icc 1 545).erase 273, w z) +
        ∑ z ∈ Icc 1 545, (lowRep A z - 1) * w z ≤
      (∑ x ∈ A, w x) + (∑ x ∈ A, w (546 - x)) +
      (∑ x ∈ A.filter (fun x => x % 2 = 0), w (x / 2)) +
      (∑ p ∈ ltPairs A, w (p.2 - p.1)) +
      (∑ p ∈ lowPairs A, w (p.1 + p.2)) +
      ∑ p ∈ highPairs A, w (p.1 + p.2)) :
    target w + repeats A w + ∑ p ∈ spillPairs A, w (p.1 + p.2) ≤
      ∑ x ∈ A, single w x + ∑ p ∈ ltPairs A, (w (p.2 - p.1) + w (p.1 + p.2)) := by
  have h0 := h
  have h1 : ∑ x ∈ A, single w x = (∑ x ∈ A, w x) + (∑ x ∈ A, w (546 - x)) +
      (∑ x ∈ A.filter (fun x => x % 2 = 0), w (x / 2)) +
      ∑ x ∈ A.filter (fun x => x < 273), w (2 * x) := by
    simp only [single, sum_add_distrib, sum_filter]
  have h2 : ∑ p ∈ lowPairs A, w (p.1 + p.2) ≤
      ∑ p ∈ (ltPairs A).filter (fun p => p.2 < 273), w (p.1 + p.2) +
        ∑ x ∈ A.filter (fun x => x < 273), w (2 * x) := by
    have e : ∑ x ∈ A.filter (fun x => x < 273), w (2 * x) =
        ∑ p ∈ (A.filter (fun x => x < 273)).image (fun x => (x, x)), w (p.1 + p.2) := by
      rw [sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
      exact sum_congr rfl fun x _ => by rw [two_mul]
    rw [e, ← sum_union]
    · refine sum_le_sum_of_subset ?_
      rintro ⟨a, b⟩ hp
      simp only [lowPairs, ltPairs, mem_filter, mem_product, mem_union, mem_image,
        Prod.mk.injEq] at hp ⊢
      rcases hp.2.1.eq_or_lt with hab | hab
      · right
        exact ⟨a, ⟨hp.1.1, by omega⟩, rfl, hab⟩
      · left
        exact ⟨⟨hp.1, hab⟩, hp.2.2⟩
    · rw [disjoint_left]
      rintro ⟨a, b⟩ hp hq
      simp only [ltPairs, mem_filter, mem_image, Prod.mk.injEq] at hp hq
      obtain ⟨x, _, rfl, rfl⟩ := hq
      omega
  have h3 : ∑ p ∈ (ltPairs A).filter (fun p => p.2 < 273), w (p.1 + p.2) +
      ∑ p ∈ highPairs A, w (p.1 + p.2) + ∑ p ∈ spillPairs A, w (p.1 + p.2) ≤
      ∑ p ∈ ltPairs A, w (p.1 + p.2) := by
    rw [← sum_union, ← sum_union]
    · refine sum_le_sum_of_subset ?_
      rintro ⟨a, b⟩ hp
      simp only [spillPairs, highPairs, ltPairs, mem_filter, mem_product, mem_union] at hp ⊢
      rcases hp with (h | h) | h
      · exact h.1
      · exact ⟨h.1, h.2.1⟩
      · exact h.1
    · rw [disjoint_left]
      rintro ⟨a, b⟩ hp hq
      simp only [spillPairs, highPairs, ltPairs, mem_filter, mem_product, mem_union] at hp hq
      omega
    · rw [disjoint_left]
      rintro ⟨a, b⟩ hp hq
      simp only [highPairs, ltPairs, mem_filter, mem_product] at hp hq
      omega
  rw [sum_add_distrib]
  unfold target repeats
  omega

/-- The weighted loss inequality for any class satisfying the terminal
coverage condition. Its cardinality is unrestricted. -/
theorem basic_of_cover (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h273 : 273 ∉ B)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B)
    (w : ℕ → ℕ) :
    let A := B.erase 546
    target w + repeats A w + ∑ p ∈ spillPairs A, w (p.1 + p.2) ≤
      ∑ x ∈ A, single w x + ∑ p ∈ ltPairs A, (w (p.2 - p.1) + w (p.1 + p.2)) := by
  exact basic_of_tokens w (TerminalTokens546.cover w B hB h273 hcover)

end ClassicalSchur.Upper26Coverage
