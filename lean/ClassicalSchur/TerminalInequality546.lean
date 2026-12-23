/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalTokens546

/-!
# The weighted inequality for a class of size 25 containing 546

`A` is the class without 546. The token cover is combined with a quadratic
bound on `w (x + y) + w (y - x)`, the square tangent and the odd count. See
`research/obstruction-closure-matrix/small-certificate/README.md`.
-/

namespace ClassicalSchur.TerminalInequality546
open Finset TerminalTokens546

/-- What the certificate uses about the 24 members other than 546. -/
structure Good (A : Finset ℕ) : Prop where
  card : A.card = 24
  mem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273
  sum : ∀ x ∈ A, ∀ y ∈ A, x + y ≠ 546
  tokens : ∀ w : ℕ → ℕ, (∑ z ∈ (Icc 1 545).erase 273, w z) +
        ∑ z ∈ Icc 1 545, (lowRep A z - 1) * w z ≤
      (∑ x ∈ A, w x) + (∑ x ∈ A, w (546 - x)) +
      (∑ x ∈ A.filter (fun x => x % 2 = 0), w (x / 2)) +
      (∑ p ∈ ltPairs A, w (p.2 - p.1)) +
      (∑ p ∈ lowPairs A, w (p.1 + p.2)) +
      ∑ p ∈ highPairs A, w (p.1 + p.2)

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

/-- Occurrences attached to a single member. -/
def single (w : ℕ → ℕ) (x : ℕ) : ℕ :=
  w x + w (546 - x) + (if x % 2 = 0 then w (x / 2) else 0) +
    if x < 273 then w (2 * x) else 0

/-- Pairs whose sum exceeds 546. -/
def spillPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (ltPairs A).filter fun p => 546 < p.1 + p.2

def repeats (A : Finset ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ z ∈ Icc 1 545, (lowRep A z - 1) * w z

def target (w : ℕ → ℕ) : ℕ := ∑ z ∈ (Icc 1 545).erase 273, w z

theorem basic {A : Finset ℕ} (h : Good A) (w : ℕ → ℕ) :
    target w + repeats A w + ∑ p ∈ spillPairs A, w (p.1 + p.2) ≤
      ∑ x ∈ A, single w x + ∑ p ∈ ltPairs A, (w (p.2 - p.1) + w (p.1 + p.2)) := by
  have h0 := h.tokens w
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

/-- At least eight members are odd. -/
theorem odd_count {A : Finset ℕ} (h : Good A) : 8 ≤ ∑ x ∈ A, x % 2 := by
  have h0 := basic h (fun z => z % 2)
  have ht : target (fun z => z % 2) = 272 := by decide +kernel
  have h1 : ∑ x ∈ A, single (fun z => z % 2) x ≤ ∑ x ∈ A, (x % 2 + 1) := by
    refine sum_le_sum fun x hx => ?_
    have := h.mem x hx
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
  have h4 : ∑ x ∈ A, x % 2 + ∑ x ∈ A, (1 - x % 2) = 24 := by
    rw [← sum_add_distrib, ← h.card, card_eq_sum_ones]
    exact sum_congr rfl fun x _ => by omega
  rw [sum_add_distrib, ← card_eq_sum_ones, h.card] at h1
  rw [ht] at h0
  by_contra hc
  generalize ∑ x ∈ A, x % 2 = o at *
  generalize ∑ x ∈ A, (1 - x % 2) = e at *
  have h5 := h0.trans (add_le_add h1 (h2.trans (Nat.mul_le_mul_left 2 h3)))
  have he : e = 24 - o := by omega
  subst he
  have ho : o < 8 := by omega
  interval_cases o <;> omega

/-- The tilted price of a member. -/
def price (w : ℕ → ℕ) (Q : ℤ) (j k : ℤ) (x : ℕ) : ℤ :=
  8 * (w x + w (546 - x)) + (if x % 2 = 0 then 8 * (w (x / 2) : ℤ) else 0) +
    (if x < 273 then 4 * (w (2 * x) : ℤ) else -4 * (w (2 * x) : ℤ)) -
    8 * j * (Q - w x) + k * Q * (x % 2 : ℕ)

/-- Quadratic bound on every ordered pair, doubles included. -/
def PairBound (w : ℕ → ℕ) (Q E : ℤ) : Prop :=
  ∀ x y : ℕ, 1 ≤ x → x ≤ y → y ≤ 545 →
    Q * (w (x + y) + w (y - x)) + 2 * (Q - w x) * (Q - w y) ≤ 2 * Q * (Q + E)

theorem weighted {A : Finset ℕ} (h : Good A) (w : ℕ → ℕ) (Q E j k : ℤ)
    (hQ : 0 < Q) (hk : 0 ≤ k) (hw : PairBound w Q E) :
    8 * (target w : ℤ) - 4608 * (Q + E) - 2 * j ^ 2 * Q + 8 * k * Q +
        8 * (∑ p ∈ spillPairs A, w (p.1 + p.2) : ℕ) + 8 * (repeats A w : ℤ) ≤
      ∑ x ∈ A, price w Q j k x := by
  have h0 := basic h w
  have ho := odd_count h
  let c : ℕ → ℤ := fun x => Q - w x
  let G : ℕ × ℕ → ℤ := fun p => (w (p.2 - p.1) : ℤ) + w (p.1 + p.2)
  have hlt : ∀ p ∈ ltPairs A, Q * G p ≤ 2 * Q * (Q + E) - 2 * (c p.1 * c p.2) := by
    intro p hp
    simp only [ltPairs, mem_filter, mem_product] at hp
    have h1 := h.mem _ hp.1.1
    have h2 := h.mem _ hp.1.2
    have := hw p.1 p.2 h1.1 hp.2.le h2.2.1
    simp only [G, c]
    linarith
  have hdiag : ∀ x ∈ A, Q * (w (2 * x) : ℤ) ≤ 2 * Q * (Q + E) - 2 * (c x * c x) := by
    intro x hx
    have h1 := h.mem _ hx
    have h2 := hw x x h1.1 le_rfl h1.2.1
    have h3 : 0 ≤ Q * (w (x - x) : ℤ) := by positivity
    rw [← two_mul] at h2
    simp only [c]
    linarith
  have sq : (∑ x ∈ A, c x) * (∑ x ∈ A, c x) =
      ∑ x ∈ A, c x * c x + 2 * ∑ p ∈ ltPairs A, c p.1 * c p.2 := by
    rw [sum_mul_sum, ← sum_product']
    have e1 := sum_filter_add_sum_filter_not (A ×ˢ A) (fun p => p.1 < p.2)
      (fun p => c p.1 * c p.2)
    have e2 := sum_filter_add_sum_filter_not ((A ×ˢ A).filter fun p => ¬ p.1 < p.2)
      (fun p => p.2 < p.1) (fun p => c p.1 * c p.2)
    have e3' : ((A ×ˢ A).filter fun p => ¬ p.1 < p.2).filter (fun p => p.2 < p.1) =
        (A ×ˢ A).filter fun p => p.2 < p.1 := by
      rw [filter_filter]
      exact filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have e3 : ∑ p ∈ ((A ×ˢ A).filter fun p => ¬ p.1 < p.2).filter (fun p => p.2 < p.1),
        c p.1 * c p.2 = ∑ p ∈ ltPairs A, c p.1 * c p.2 := by
      rw [e3', swap]
      exact sum_congr rfl fun p _ => mul_comm _ _
    have e4 : ∑ p ∈ ((A ×ˢ A).filter fun p => ¬ p.1 < p.2).filter (fun p => ¬ p.2 < p.1),
        c p.1 * c p.2 = ∑ x ∈ A, c x * c x := by
      refine (sum_bij (fun x _ => (x, x)) ?_ ?_ ?_ ?_).symm
      · intro x hx
        simp [hx]
      · intro x _ y _ h
        exact (Prod.mk.inj h).1
      · rintro ⟨a, b⟩ hp
        simp only [mem_filter, mem_product] at hp
        have : a = b := by omega
        exact ⟨a, hp.1.1.1, by rw [this]⟩
      · intro x _
        rfl
    change ∑ p ∈ ltPairs A, c p.1 * c p.2 + _ = _ at e1
    linarith
  have hcard : 2 * (ltPairs A).card + 24 = 24 * 24 := by
    have e := TerminalTokens546.ltPairs_card A
    rwa [h.card] at e
  have s1 := sum_le_sum hlt
  have s2 := sum_le_sum hdiag
  rw [← mul_sum, sum_sub_distrib, sum_const, ← mul_sum, nsmul_eq_mul] at s1 s2
  rw [h.card] at s2
  have hc : ((ltPairs A).card : ℤ) = 276 := by omega
  rw [hc] at s1
  have tangent : 0 ≤ (2 * (∑ x ∈ A, c x) - j * Q) ^ 2 := sq_nonneg _
  have key : 8 * ∑ p ∈ ltPairs A, G p + 4 * ∑ x ∈ A, (w (2 * x) : ℤ) ≤
      4608 * (Q + E) - 8 * j * ∑ x ∈ A, c x + 2 * j ^ 2 * Q := by
    refine le_of_mul_le_mul_left ?_ hQ
    push_cast at s2
    nlinarith
  have hp : ∑ x ∈ A, price w Q j k x = 8 * ((∑ x ∈ A, single w x : ℕ) : ℤ) -
      4 * ∑ x ∈ A, (w (2 * x) : ℤ) - 8 * j * ∑ x ∈ A, c x +
      k * Q * ((∑ x ∈ A, x % 2 : ℕ) : ℤ) := by
    push_cast
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [price, single, c]
    push_cast
    split <;> split <;> ring
  rw [hp]
  zify at h0 ho
  have ho' : k * Q * 8 ≤ k * Q * ∑ x ∈ A, ((x : ℤ) % 2) :=
    mul_le_mul_of_nonneg_left ho (by positivity)
  push_cast at h0 ⊢
  simp only [G] at key
  linarith

end ClassicalSchur.TerminalInequality546
