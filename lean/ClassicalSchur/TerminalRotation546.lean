/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalInsert546

/-!
# Inserting many sites above 273 at once

A set with at most six members below 546 leaves most sites of `[274, 545]` free, and free sites
above 273 can enter together when no difference of two of them is a member. An interval of
residues, averaged over its shifts, selects such sites.

Source: `research/obstruction-closure-matrix/small-certificate/rotations/README.md`.
-/

namespace ClassicalSchur.TerminalRotation546
open Finset TerminalInsert546

private theorem shifts {m w : ℕ} (hw : w ≤ m) (a : ℕ) :
    w ≤ ((range m).filter fun t => (a + t) % m < w).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  have ha := Nat.mod_lt a hm
  have key : ∀ s < w, (a + (s + (m - a % m)) % m) % m = s := by
    intro s hs
    have h : a + (s + (m - a % m)) = s + m * (a / m + 1) := by
      have := Nat.mod_add_div a m
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [Nat.add_mod_mod, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  calc w = (range w).card := (card_range w).symm
    _ ≤ _ := card_le_card_of_injOn (fun s => (s + (m - a % m)) % m)
      (fun s hs => by
        have hs := mem_range.mp (mem_coe.mp hs)
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩)
        rw [key s hs]; exact hs)
      (fun s hs t ht h => by
        have hs := mem_range.mp (mem_coe.mp hs)
        have ht := mem_range.mp (mem_coe.mp ht)
        have h : (s + (m - a % m)) % m = (t + (m - a % m)) % m := h
        rw [← key s hs, ← key t ht, h])

/-- If every member of `D` is far from 0 after multiplication by `j` modulo `m`, then a part of
`F` of proportion at least `w / m` has no two elements that differ by a member of `D`. -/
theorem rotate (F D : Finset ℕ) {m j w : ℕ} (hw : w ≤ m)
    (hD : ∀ d ∈ D, w ≤ j * d % m ∧ j * d % m + w ≤ m) :
    ∃ Y ⊆ F, w * F.card ≤ m * Y.card ∧ ∀ x ∈ Y, ∀ y ∈ Y, ∀ d ∈ D, x + d ≠ y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨∅, empty_subset _, by simp [Nat.le_zero.mp hw], by simp⟩
  let Y := fun t => F.filter fun x => (j * x + t) % m < w
  have hs : F.card * w ≤ ∑ t ∈ range m, (Y t).card := by
    simp only [Y, card_filter]
    rw [sum_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x _ => ?_
    rw [← card_filter]
    exact shifts hw _
  obtain ⟨t, -, ht⟩ : ∃ t ∈ range m, w * F.card ≤ m * (Y t).card := by
    by_contra hn
    push Not at hn
    have h1 := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne') hn
    rw [← mul_sum, sum_const, card_range, smul_eq_mul] at h1
    have := Nat.lt_of_mul_lt_mul_left h1
    rw [mul_comm] at hs
    omega
  refine ⟨Y t, filter_subset _ _, ht, ?_⟩
  intro x hx y hy d hd hxy
  have hx := (mem_filter.mp hx).2
  have hy := (mem_filter.mp hy).2
  obtain ⟨h1, h2⟩ := hD d hd
  have e : (j * y + t) % m = (j * x + t) % m + j * d % m := by
    rw [← hxy, show j * (x + d) + t = (j * x + t) + j * d by ring, Nat.add_mod,
      Nat.mod_eq_of_lt (by omega)]
  omega

/-- The free sites above 273. -/
noncomputable def high (S : Finset ℕ) : Finset ℕ := (free S).filter (273 < ·)

/-- Free sites above 273 can enter together if no member is a difference of two of them. -/
theorem together {S Y : Finset ℕ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 546) (hs : SF S) (hY : Y ⊆ high S)
    (hd : ∀ x ∈ Y, ∀ y ∈ Y, ∀ d ∈ S, x + d ≠ y) : SF (S ∪ Y) := by
  have one {y : ℕ} (hy : y ∈ Y) : 273 < y ∧ SF (insert y S) :=
    ⟨(mem_filter.mp (hY hy)).2, (mem_free.mp (mem_filter.mp (hY hy)).1).2.2⟩
  have top {z : ℕ} (hz : z ∈ S ∪ Y) : z ≤ 546 := by
    rcases mem_union.mp hz with h | h
    · exact (hS z h).2
    · exact (mem_Icc.mp (mem_free.mp (mem_filter.mp (hY h)).1).1).2
  intro x hx y hy hxy
  have ht := top hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · rcases mem_union.mp hxy with h | h
    · exact hs x hx y hy h
    · exact (one h).2 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) (mem_insert_self _ _)
  · rcases mem_union.mp hxy with h | h
    · exact (one hy).2 x (mem_insert_of_mem hx) y (mem_insert_self _ _) (mem_insert_of_mem h)
    · exact hd y hy _ h x hx (Nat.add_comm y x)
  · rcases mem_union.mp hxy with h | h
    · exact (one hx).2 x (mem_insert_self _ _) y (mem_insert_of_mem hy) (mem_insert_of_mem h)
    · exact hd x hx _ h y hy rfl
  · have := (one hx).1
    have := (one hy).1
    omega

/-- At least `272 - q - p - (τ(p) - τ(h)) - q (p + h)` sites above 273 are free, for `q` members in
`[274, 545]`, `p` members up to 272 and `h` members up to 136, where `τ(p) = p (p + 1) / 2`. -/
theorem high_card {S : Finset ℕ} (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 546) (h546 : 546 ∈ S) (hs : SF S) :
    272 + ((S.filter (· ≤ 136)).card + 1).choose 2 ≤ (high S).card +
      ((S.erase 546).filter (273 < ·)).card + (S.filter (· ≤ 272)).card +
      ((S.filter (· ≤ 272)).card + 1).choose 2 +
      ((S.erase 546).filter (273 < ·)).card *
        ((S.filter (· ≤ 272)).card + (S.filter (· ≤ 136)).card) := by
  classical
  set Q := (S.erase 546).filter (273 < ·)
  set P := S.filter (· ≤ 272)
  set H := S.filter (· ≤ 136)
  have hHP : H ⊆ P := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, by omega⟩
  have mid : 273 ∉ S := fun h => hs 273 h 273 h h546
  have split {x : ℕ} (hx : x ∈ S) (hne : x ≠ 546) : x ∈ P ∨ x ∈ Q := by
    by_cases h : x ≤ 272
    · exact Or.inl (mem_filter.mpr ⟨hx, h⟩)
    · have : x ≠ 273 := fun e => mid (e ▸ hx)
      exact Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hx⟩, by omega⟩)
  -- the sums of two low members that can exceed 273
  let U := P.sym2 \ H.sym2
  have cU : U.card + (H.card + 1).choose 2 = (P.card + 1).choose 2 := by
    have := card_sdiff_add_card_eq_card (sym2_mono hHP)
    rwa [card_sym2, card_sym2] at this
  let add : Sym2 ℕ → ℕ := Sym2.lift ⟨fun a b => a + b, fun a b => Nat.add_comm a b⟩
  let V : Finset (ℕ × ℕ × Bool) :=
    (Q ×ˢ P).image (fun p => (p.1, p.2, true)) ∪ (Q ×ˢ H).image (fun p => (p.1, p.2, false))
  let val : ℕ × ℕ × Bool → ℕ := fun p => if p.2.2 ∧ p.1 + p.2.1 ≤ 545 then p.1 + p.2.1 else p.1 - p.2.1
  have cV : V.card ≤ Q.card * (P.card + H.card) := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (card_image_le.trans (card_product _ _).le)
      (card_image_le.trans (card_product _ _).le)
  have cover : Icc 274 545 ⊆ high S ∪ (Q ∪ (P.image (546 - ·) ∪ (U.image add ∪ V.image val))) := by
    intro z hz
    obtain ⟨z1, z2⟩ := mem_Icc.mp hz
    simp only [mem_union]
    have low {a : ℕ} (ha : a ∈ P) : a ∈ S ∧ 1 ≤ a ∧ a ≤ 272 :=
      ⟨(mem_filter.mp ha).1, (hS a (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
    have up {a : ℕ} (ha : a ∈ Q) : a ∈ S ∧ 274 ≤ a ∧ a ≤ 545 := by
      obtain ⟨h1, h2⟩ := mem_filter.mp ha
      obtain ⟨h3, h4⟩ := mem_erase.mp h1
      have := (hS a h4).2
      exact ⟨h4, h2, by omega⟩
    have plus {x y : ℕ} (hx : x ∈ Q) (hy : y ∈ P) (e : x + y = z) : z ∈ V.image val :=
      mem_image.mpr ⟨(x, y, true), mem_union_left _ (mem_image.mpr ⟨(x, y),
        mem_product.mpr ⟨hx, hy⟩, rfl⟩), by simp only [val]; rw [ite_eq_left ⟨trivial, by omega⟩, e]⟩
    rcases coverage S hS hs z (by omega) (by omega) with h | h | ⟨a, ha, b, hb, e⟩ |
      ⟨a, ha, b, hb, e⟩ | h
    · exact Or.inl (mem_filter.mpr ⟨h, z1⟩)
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, h⟩, z1⟩))
    · refine Or.inr (Or.inr (Or.inr ?_))
      have a1 := (hS a ha).1
      have b1 := (hS b hb).1
      rcases split ha (by omega) with pa | qa <;> rcases split hb (by omega) with pb | qb
      · refine Or.inl (mem_image.mpr ⟨s(a, b), mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨pa, pb⟩, ?_⟩, e⟩)
        intro h
        obtain ⟨h1, h2⟩ := mk_mem_sym2_iff.mp h
        have := (mem_filter.mp h1).2
        have := (mem_filter.mp h2).2
        omega
      · exact Or.inr (plus qb pa (by omega))
      · exact Or.inr (plus qa pb e)
      · have := up qa
        have := up qb
        omega
    · rcases eq_or_ne b 546 with rfl | hb'
      · refine Or.inr (Or.inr (Or.inl (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, by omega⟩, ?_⟩)))
        omega
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        have a1 := (hS a ha).1
        have qb : b ∈ Q := (split hb hb').resolve_left fun h => by have := low h; omega
        have pa : a ∈ P := (split ha (by have := up qb; omega)).resolve_right fun h => by
          have := up h; have := up qb; omega
        by_cases hh : a ≤ 136
        · refine mem_image.mpr ⟨(b, a, false), mem_union_right _ (mem_image.mpr ⟨(b, a),
            mem_product.mpr ⟨qb, mem_filter.mpr ⟨ha, hh⟩⟩, rfl⟩), ?_⟩
          simp only [val, Bool.false_eq_true, false_and, ite_false]
          omega
        · refine mem_image.mpr ⟨(b, a, true), mem_union_left _ (mem_image.mpr ⟨(b, a),
            mem_product.mpr ⟨qb, pa⟩, rfl⟩), ?_⟩
          simp only [val]
          rw [ite_eq_right (by rintro ⟨-, h⟩; omega)]
          omega
    · have := (hS _ h).2
      omega
  have h1 := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _)) _)) _))
  rw [Nat.card_Icc] at h1
  have h2 : (P.image (546 - ·)).card ≤ P.card := card_image_le
  have h3 : (U.image add).card ≤ U.card := card_image_le
  have h4 : (V.image val).card ≤ V.card := card_image_le
  omega

end ClassicalSchur.TerminalRotation546
