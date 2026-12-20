/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib

/-!
# Charging individually admissible sites to blockers

The combinatorial part of `research/obstruction-closure-matrix/two-insertions.md`.
The hypotheses on the weights separate the matching from the trigonometric estimates.
-/

namespace ClassicalSchur.TerminalMatching546

open Finset

/-- Above 273 only a difference can block a pair. Three ordered sites would
give three differences in the sum-free set, one the sum of the other two. -/
private theorem high_card (B P : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x+y ∉ B)
    (hp : ∀ x ∈ P, 1 ≤ x ∧ x ≤ 546 ∧ x ≠ 273)
    (hpair : ∀ x ∈ P, ∀ y ∈ P, x < y → y = 2*x ∨ y-x ∈ B ∨ y+x ∈ B) :
    (P.filter fun x => ¬ x ≤ 272).card ≤ 2 := by
  let U := P.filter fun x => ¬ x ≤ 272
  change U.card ≤ 2
  obtain h | h := U.eq_empty_or_nonempty
  · simp [h]
  have diff : ∀ x ∈ U, ∀ y ∈ U, x < y → y-x ∈ B := by
    intro x hx y hy hxy
    obtain ⟨hxP, hx'⟩ := mem_filter.mp hx
    obtain ⟨hyP, hy'⟩ := mem_filter.mp hy
    have hxB := hp x hxP
    have hyB := hp y hyP
    rcases hpair x hxP y hyP hxy with hd | hd | hd
    · omega
    · exact hd
    · have := hB _ hd
      omega
  let x := U.min' h
  let z := U.max' h
  have hx : x ∈ U := U.min'_mem h
  have hz : z ∈ U := U.max'_mem h
  suffices U ⊆ {x, z} from (card_le_card this).trans card_le_two
  intro y hy
  simp only [mem_insert, mem_singleton]
  by_contra! hn
  have hxy : x < y := lt_of_le_of_ne (U.min'_le y hy) hn.1.symm
  have hyz : y < z := lt_of_le_of_ne (U.le_max' y hy) hn.2
  apply hs _ (diff x hx y hy hxy) _ (diff y hy z hz hyz)
  rw [show y-x + (z-y) = z-x by omega]
  exact diff x hx z hz (hxy.trans hyz)

/-- Fix the largest low site. Each smaller low site except its half fits
in the unused allowance of a distinct blocker below 546. -/
private theorem match_smaller (B D : Finset ℕ) (y : ℕ) (hy : y ≤ 272)
    (hd : ∀ x ∈ D, x < y ∧ (y-x ∈ B ∨ y+x ∈ B))
    (f w : ℕ → ℝ) (hb : ∀ b ∈ B.erase 546, f b ≤ 19/8)
    (hm : ∀ x y b : ℕ, x < y → y ≤ 272 → (b = y-x ∨ b = y+x) → f b + w x ≤ 19/8) :
    ∑ x ∈ D, w x ≤ ∑ b ∈ B.erase 546, (19/8 - f b) := by
  let g (x : ℕ) := if y-x ∈ B then y-x else y+x
  have sign (x : ℕ) : g x = y-x ∨ g x = y+x := by
    unfold g
    split <;> simp
  have inj : Set.InjOn g ↑D := by
    intro x hx z hz heq
    have hx' := (hd x hx).1
    have hz' := (hd z hz).1
    have sx := sign x
    have sz := sign z
    omega
  have sub : D.image g ⊆ B.erase 546 := by
    intro b h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    obtain ⟨hlt, hmem⟩ := hd x hx
    apply mem_erase.mpr
    constructor
    · have sx := sign x
      omega
    · unfold g
      split
      · assumption
      · exact hmem.resolve_left (by assumption)
  calc
    ∑ x ∈ D, w x ≤ ∑ x ∈ D, (19/8 - f (g x)) := by
      apply sum_le_sum
      intro x hx
      linarith only [hm x y (g x) (hd x hx).1 hy (sign x)]
    _ = ∑ b ∈ D.image g, (19/8 - f b) := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun b h _ => sub_nonneg.mpr (hb b h)

private theorem low_weight (B L : Finset ℕ)
    (hL : ∀ x ∈ L, x ≤ 272)
    (hpair : ∀ x ∈ L, ∀ y ∈ L, x < y → y = 2*x ∨ y-x ∈ B ∨ y+x ∈ B)
    (f w : ℕ → ℝ) (hb : ∀ b ∈ B.erase 546, f b ≤ 19/8)
    (hm : ∀ x y b : ℕ, x < y → y ≤ 272 → (b = y-x ∨ b = y+x) → f b + w x ≤ 19/8)
    (hl : ∀ x : ℕ, x ≤ 272 → w x ≤ 1.71)
    (hq : ∀ x : ℕ, x ≤ 136 → w x ≤ 5/8) :
    ∑ x ∈ L, w x ≤ (∑ b ∈ B.erase 546, (19/8 - f b)) + 1.71 + 5/8 := by
  obtain h | h := L.eq_empty_or_nonempty
  · have hn : 0 ≤ ∑ b ∈ B.erase 546, (19/8 - f b) :=
      sum_nonneg fun b hmem => sub_nonneg.mpr (hb b hmem)
    rw [h, sum_empty]
    linarith only [hn]
  let y := L.max' h
  have hy : y ∈ L := L.max'_mem h
  have hy' := hL y hy
  let H := (L.erase y).filter fun x => y = 2*x
  let D := (L.erase y).filter fun x => ¬ y = 2*x
  have half : ∑ x ∈ H, w x ≤ 5/8 := by
    have hc : H.card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb'
      have ha' := (mem_filter.mp ha).2
      have hb'' := (mem_filter.mp hb').2
      omega
    have hw : ∀ x ∈ H, w x ≤ 5/8 := by
      intro x hx
      have := (mem_filter.mp hx).2
      apply hq
      omega
    have hsum := sum_le_card_nsmul H w _ hw
    rw [nsmul_eq_mul] at hsum
    have hcast : (H.card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith only [hsum, hcast]
  have hd : ∀ x ∈ D, x < y ∧ (y-x ∈ B ∨ y+x ∈ B) := by
    intro x hx
    obtain ⟨hx', hne⟩ := mem_filter.mp hx
    obtain ⟨hxy, hxL⟩ := mem_erase.mp hx'
    have hlt : x < y := lt_of_le_of_ne (L.le_max' x hxL) hxy
    exact ⟨hlt, (hpair x hxL y hy hlt).resolve_left hne⟩
  have hsplit : (∑ x ∈ H, w x) + (∑ x ∈ D, w x) = ∑ x ∈ L.erase y, w x :=
    sum_filter_add_sum_filter_not (L.erase y) (fun x => y = 2*x) w
  rw [← add_sum_erase L w hy, ← hsplit]
  linarith only [half, hl y hy', match_smaller B D y hy' hd f w hb hm]

/-- The total contribution of the 24 blockers and all individually admissible
sites under the assumption that no two sites can be inserted together. -/
theorem charge (B P : Finset ℕ) (hk : B.card = 24) (ht : 546 ∈ B)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x+y ∉ B)
    (hp : ∀ x ∈ P, 1 ≤ x ∧ x ≤ 546 ∧ x ≠ 273)
    (hpair : ∀ x ∈ P, ∀ y ∈ P, x < y → y = 2*x ∨ y-x ∈ B ∨ y+x ∈ B)
    (f w : ℕ → ℝ) (he : f 546 ≤ 0.71) (hb : ∀ b : ℕ, b < 546 → f b ≤ 19/8)
    (hm : ∀ x y b : ℕ, x < y → y ≤ 272 → (b = y-x ∨ b = y+x) → f b + w x ≤ 19/8)
    (hl : ∀ x : ℕ, x ≤ 272 → w x ≤ 1.71)
    (hq : ∀ x : ℕ, x ≤ 136 → w x ≤ 5/8)
    (hu : ∀ x, w x ≤ 2) :
    (∑ b ∈ B, f b) + (∑ x ∈ P, w x) ≤ 61.67 := by
  let L := P.filter fun x => x ≤ 272
  let U := P.filter fun x => ¬ x ≤ 272
  have hupper : ∑ x ∈ U, w x ≤ 4 := by
    have hc : (U.card : ℝ) ≤ 2 := by exact_mod_cast high_card B P hB hs hp hpair
    have hsum := sum_le_card_nsmul U w 2 fun x _ => hu x
    rw [nsmul_eq_mul] at hsum
    linarith only [hc, hsum]
  have hb' : ∀ b ∈ B.erase 546, f b ≤ 19/8 := by
    intro b h
    obtain ⟨hne, hmem⟩ := mem_erase.mp h
    exact hb b (lt_of_le_of_ne (hB b hmem).2 hne)
  have hlower := low_weight B L (fun _ h => (mem_filter.mp h).2)
    (fun x hx y hy => hpair x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    f w hb' hm hl hq
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem ht, hk] at hlower
  norm_num at hlower
  rw [← add_sum_erase B f ht, ← sum_filter_add_sum_filter_not P (fun x => x ≤ 272) w]
  linarith only [he, hlower, hupper]

end ClassicalSchur.TerminalMatching546
