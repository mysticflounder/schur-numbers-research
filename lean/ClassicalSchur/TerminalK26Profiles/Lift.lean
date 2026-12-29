/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Bind

/-! The odd-site count for the size-26 profile in PROFILES.md. -/
namespace OddAudit
open Finset

def targets := (Icc 1 545).filter (fun z : ℕ => z % 2 = 1)

theorem targets_card : targets.card = 273 := by
  have he : targets = (range 273).image (fun i => 2 * i + 1) := by
    ext z
    simp only [targets, mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · intro h
      exact ⟨z / 2, by omega, by omega⟩
    · rintro ⟨i, hi, hz⟩
      omega
  rw [he, card_image_of_injective _ (by intro a b h; dsimp at h; omega), card_range]

def hits (X Y : Finset ℕ) : Multiset ℕ :=
  (X.val.bind fun x =>
    x ::ₘ (546 - x) ::ₘ (Y.val.bind fun y =>
      (x + y) ::ₘ (Nat.dist x y) ::ₘ (0 : Multiset ℕ))) +
    {273} + Y.val.map (fun y => y / 2)

private theorem mem_hits (X Y : Finset ℕ) (z : ℕ) :
    z ∈ hits X Y ↔
      ((∃ x ∈ X, z = x ∨ z = 546 - x ∨ ∃ y ∈ Y, z = x+y ∨ z = Nat.dist x y)
         ∨ z = 273) ∨ ∃ y ∈ Y, y/2 = z := by
  simp only [hits, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_cons, Multiset.mem_singleton,
    Multiset.notMem_zero, or_false, Finset.mem_val, Multiset.mem_map]

private theorem hits_card (X Y : Finset ℕ) (hx : X.card = 19) (hy : Y.card = 6) :
    (hits X Y).card = 273 := by
  simp [hits, hx, hy]

private theorem hits_sum (X Y : Finset ℕ) (f : ℕ → ℕ) :
    ((hits X Y).map f).sum =
    (∑ x ∈ X, (f x + f (546-x) + ∑ y ∈ Y, (f (x+y) + f (Nat.dist x y)))) +
      f 273 + ∑ y ∈ Y, f (y/2) := by
  simp [hits, Multiset.map_bind, Finset.sum_add_distrib, add_assoc]
  ac_rfl

theorem cover_hits (B X Y : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (hX : ∀ x ∈ B, x%2=1 → x ∈ X)
    (hY : ∀ y ∈ B, y%2≠1 → y ≠ 546 → y ∈ Y)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z % 2 = 1 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) :
    targets.val ≤ hits X Y := by
  apply (Multiset.le_iff_subset targets.nodup).mpr
  intro z hz
  obtain ⟨hzI, hzodd⟩ := mem_filter.mp (show z ∈ targets from hz)
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hzI
  rw [mem_hits]
  rcases hc z hlo (by omega) hzodd with hm | ⟨a,ha,b,hb,hab⟩ | ⟨a,ha,b,hb,hab⟩ | hm
  · exact .inl (.inl ⟨z, hX z hm hzodd, .inl rfl⟩)
  · have haI := hB a ha
    have hbI := hB b hb
    by_cases ho : a%2=1
    · exact .inl (.inl ⟨a, hX a ha ho,
        .inr (.inr ⟨b, hY b hb (by omega) (by omega), .inl hab.symm⟩)⟩)
    · exact .inl (.inl ⟨b, hX b hb (by omega),
        .inr (.inr ⟨a, hY a ha ho (by omega), .inl (by omega)⟩)⟩)
  · have haI := hB a ha
    have hbI := hB b hb
    by_cases he : b = 546
    · exact .inl (.inl ⟨a, hX a ha (by omega), .inr (.inl (by omega))⟩)
    by_cases ho : a%2=1
    · exact .inl (.inl ⟨a, hX a ha ho,
        .inr (.inr ⟨b, hY b hb (by omega) he, .inr (by unfold Nat.dist; omega)⟩)⟩)
    · exact .inl (.inl ⟨b, hX b hb (by omega),
        .inr (.inr ⟨a, hY a ha ho (by omega), .inr (by unfold Nat.dist; omega)⟩)⟩)
  · by_cases he : 2*z = 546
    · exact .inl (.inr (by omega))
    exact .inr ⟨2*z, hY (2*z) hm (by omega) he, by omega⟩


/-- With 19 odd sites every possible odd hit occurs once, including the half of 546. -/
theorem lift_odd (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hodd : (B.filter fun x => x % 2 = 1).card = 19)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z % 2 = 1 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) :
    ∃ X Y : Finset ℕ, X.card = 19 ∧ Y.card = 6 ∧
      X ⊆ Icc 1 545 ∧ Y ⊆ Icc 1 545 ∧
      (∀ x ∈ X, x % 2 = 1) ∧ (∀ y ∈ Y, y % 4 = 2) ∧
      ∀ f : ℕ → ℕ,
        (∑ z ∈ (Icc 1 545).filter (fun z => z%2=1), f z) =
        (∑ x ∈ X, (f x + f (546-x) + ∑ y ∈ Y, (f (x+y) + f (Nat.dist x y)))) +
          f 273 + ∑ y ∈ Y, f (y/2) := by
  let X := B.filter fun x => x % 2 = 1
  let E := B.filter fun x => ¬ x % 2 = 1
  let Y := E.erase 546
  have he : E.card = 7 := by
    have h := card_filter_add_card_filter_not (s := B) (fun x => x % 2 = 1)
    change X.card + E.card = B.card at h
    change X.card = 19 at hodd
    omega
  have hy : Y.card = 6 := by
    have hmem : 546 ∈ E := mem_filter.mpr ⟨h546, by decide⟩
    rw [show Y = E.erase 546 from rfl, card_erase_of_mem hmem, he]
  have hle := cover_hits B X Y hB
    (fun _ hm ho => mem_filter.mpr ⟨hm, ho⟩)
    (fun _ hm ho hn => mem_erase.mpr ⟨hn, mem_filter.mpr ⟨hm, ho⟩⟩) hc
  have heq : targets.val = hits X Y :=
    Multiset.eq_of_le_of_card_le hle (by rw [hits_card X Y hodd hy, card_val, targets_card])
  refine ⟨X, Y, hodd, hy, ?_, ?_, fun _ hx => (mem_filter.mp hx).2, ?_, ?_⟩
  · intro x hx
    obtain ⟨hm, ho⟩ := mem_filter.mp hx
    have hb := hB x hm
    exact mem_Icc.mpr ⟨hb.1, by omega⟩
  · intro y hy'
    obtain ⟨hn, hm⟩ := mem_erase.mp hy'
    have hb := hB y (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨hb.1, by omega⟩
  · intro y hy'
    have hhalf : y/2 ∈ targets.val := by
      rw [heq, mem_hits]
      exact .inr ⟨y, hy', rfl⟩
    have hh := (mem_filter.mp (show y/2 ∈ targets from hhalf)).2
    have ho := (mem_filter.mp (mem_erase.mp hy').2).2
    omega
  · intro f
    change (targets.val.map f).sum = _
    rw [heq, hits_sum]

end OddAudit
