/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Terminal710Fits

/-!
# Exhaustive parity splits

The states in the odd-pilot certificate for the (7, 10) profile replace a cell
by two halves, dropping empty sides. Every realization chooses a legal count
in the left half. The other cells retain their assigned points.
-/

namespace ClassicalSchur.Terminal710
open Finset

private theorem joinFits {s t : List Cell} {A B : Finset Nat}
    (ha : Fits s A) (hb : Fits t B) (hd : Disjoint A B) : Fits (s ++ t) (A ∪ B) := by
  induction ha with
  | nil => simpa using hb
  | cons hc hu hd' _ ih =>
    obtain ⟨h₁, h₂⟩ := disjoint_union_left.mp hd
    rw [List.cons_append, union_assoc]
    exact .cons hc hu (disjoint_union_right.mpr ⟨hd', h₁⟩) (ih h₂)

private theorem oneFits {a b n : Nat} {U : Finset Nat} (hc : U.card = n)
    (hu : ∀ x ∈ U, InCell ⟨a,b,n⟩ x) : Fits (cell a b n) U := by
  unfold cell
  cases he : Nat.beq n 0 with
  | false =>
    simpa using (Fits.cons (c := ⟨a,b,n⟩) hc hu (disjoint_empty_right _) .nil)
  | true =>
    have hn := Nat.beq_eq.mp he
    rw [card_eq_zero.mp (hc.trans hn)]
    exact .nil

/-- Map one parity class to its consecutive indices, even for an empty side. -/
private theorem sideBound {U : Finset Nat} {a w : Nat}
    (hu : ∀ x ∈ U, a ≤ x ∧ x < a + 2*w ∧ x % 2 = a % 2) : U.card ≤ w := by
  calc
    U.card ≤ (range w).card := by
      apply card_le_card_of_injOn (fun x => (x-a)/2)
      · intro x hx
        have := hu x hx
        apply mem_range.mpr
        change (x-a)/2 < w
        omega
      · intro x hx y hy he
        have h₁ := hu x hx
        have h₂ := hu y hy
        change (x-a)/2 = (y-a)/2 at he
        omega
    _ = w := card_range _

private theorem inChildren {pre suf : List Cell} {c : Cell} {k : Nat}
    (h₁ : c.n ≤ k + (width c - half c)) (h₂ : k ≤ half c) (h₃ : k ≤ c.n) :
    child pre suf c k ∈ children pre suf c := by
  refine List.mem_map.mpr ⟨k - leftMin c, List.mem_range.mpr ?_, ?_⟩
  · change k - leftMin c < min c.n (half c) + 1 - leftMin c
    have : leftMin c = c.n - (width c - half c) := rfl
    omega
  · change child pre suf c (leftMin c + (k - leftMin c)) = _
    have : leftMin c = c.n - (width c - half c) := rfl
    rw [show leftMin c + (k - leftMin c) = k by omega]

private theorem splitHead {s : List Cell} {c : Cell} {U V : Finset Nat}
    (hc : U.card = c.n) (hu : ∀ x ∈ U, InCell c x)
    (hd : Disjoint U V) (hs : Fits s V) :
    ∃ t ∈ children [] s c, Fits t (U ∪ V) := by
  let mid := c.a + 2 * half c
  let L := U.filter (fun x => x < mid)
  let R := U.filter (fun x => ¬x < mid)
  have hmid : mid = c.a + 2 * half c := rfl
  have hw : width c = (c.b - c.a) / 2 + 1 := rfl
  have hhalf : half c = width c / 2 := rfl
  have hun : L ∪ R = U := by
    ext x
    simp only [L, R, mem_union, mem_filter]
    tauto
  have hdis : Disjoint L R := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have hcard : L.card + R.card = c.n := by rw [← card_union_of_disjoint hdis, hun, hc]
  have hl : L.card ≤ half c := by
    apply sideBound (a := c.a)
    intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    exact ⟨(hu x h).1, h', (hu x h).2.2⟩
  have hr : R.card ≤ width c - half c := by
    apply sideBound (a := mid)
    intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    obtain ⟨_, hxb, hpar⟩ := hu x h
    omega
  refine ⟨_, inChildren (k := L.card) (by omega) hl (by omega), ?_⟩
  have hL : Fits (cell c.a (mid - 2) L.card) L := by
    apply oneFits rfl
    intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    obtain ⟨hxa, _, hpar⟩ := hu x h
    change c.a ≤ x ∧ x ≤ mid - 2 ∧ x % 2 = c.a % 2
    omega
  have hR : Fits (cell mid c.b (c.n - L.card)) R := by
    apply oneFits (by omega)
    intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    obtain ⟨_, hxb, hpar⟩ := hu x h
    change mid ≤ x ∧ x ≤ c.b ∧ x % 2 = mid % 2
    omega
  have hf := joinFits hL hR hdis
  rw [hun] at hf
  have h := joinFits hs hf hd.symm
  rw [union_comm, ← List.append_assoc] at h
  exact h

/-- The split covers every realization, including zero-count and width-one cells. -/
theorem split_fits {pre suf : List Cell} {c : Cell} {A : Finset Nat}
    (h : Fits (pre ++ c :: suf) A) : ∃ t ∈ children pre suf c, Fits t A := by
  induction pre generalizing A with
  | nil =>
    cases h with
    | cons hc hu hd hs => exact splitHead hc hu hd hs
  | cons d pre ih =>
    cases h with
    | cons hc hu hd hs =>
      obtain ⟨_, ht, hf⟩ := ih hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      exact ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, Fits.cons hc hu hd hf⟩

/-- The four parity and side counts give a realization of the root. -/
theorem root_fits {A : Finset Nat} (hA : A ⊆ Icc 1 545) (h273 : 273 ∉ A)
    (h₁ : (A.filter fun x => x < 273 ∧ x % 2 = 1).card = 7)
    (h₂ : (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 4)
    (h₃ : (A.filter fun x => x > 273 ∧ x % 2 = 1).card = 10)
    (h₄ : (A.filter fun x => x > 273 ∧ x % 2 = 0).card = 4) :
    Fits root A := by
  let L₁ := A.filter fun x => x < 273 ∧ x % 2 = 1
  let L₀ := A.filter fun x => x < 273 ∧ x % 2 = 0
  let H₁ := A.filter fun x => x > 273 ∧ x % 2 = 1
  let H₀ := A.filter fun x => x > 273 ∧ x % 2 = 0
  have ha : L₁ ∪ (L₀ ∪ (H₁ ∪ (H₀ ∪ ∅))) = A := by
    ext x
    simp only [L₁, L₀, H₁, H₀, mem_union, mem_filter, notMem_empty, or_false]
    by_cases hx : x ∈ A
    · have hne : x ≠ 273 := by rintro rfl; contradiction
      simp only [hx, true_and, iff_true]
      omega
    · simp [hx]
  rw [← ha]
  refine .cons h₁ ?_ ?_ (.cons h₂ ?_ ?_ (.cons h₃ ?_ ?_
    (.cons h₄ ?_ (disjoint_empty_right _) .nil)))
  all_goals
    first
    | intro x hx
      obtain ⟨h, hside, hpar⟩ := mem_filter.mp hx
      have := mem_Icc.mp (hA h)
      simp only [InCell]
      omega
    | apply disjoint_left.mpr
      intro x hx hy
      simp only [L₁, L₀, H₁, H₀, mem_filter, mem_union, notMem_empty, or_false] at hx hy
      omega

end ClassicalSchur.Terminal710
