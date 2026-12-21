/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalGeometricCoverage546
import ClassicalSchur.TerminalInsert546
import ClassicalSchur.TerminalGrowth546

/-! Combined geometric coverage for saturated sum-free sets. -/

namespace ClassicalSchur.TerminalGeometricSaturated546
open Finset TerminalInsert546 TerminalGeometricCoverage546 TerminalLowPairDeficit546

set_option maxRecDepth 4096 in
/-- The combined blocker bound for an arbitrary maximal sum-free set in
    `[1,546]` containing 546. -/
theorem set_bound (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B)) :
    let C := B.filter (· ≤ 272)
    let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
    let L := C.filter (· ≤ 135)
    let U := C.filter (fun c => 136 ≤ c ∧ c ≤ 272)
    (272-H.card) + (badPairs C L).card +
      (∑ c ∈ L, (H.card - (272 - 2*c))) +
      (∑ c ∈ U, (H.card - 2*(272-c))) + Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 := by
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  have hmid : 273 ∉ B := by
    intro hm
    have hh := hs 273 hm 273 hm
    exact hh (by simpa using ht)
  have heq : B = insert 546 (C ∪ H) := by
    ext x
    constructor
    · intro hx
      have hbounds := hB x hx
      by_cases he : x = 546
      · exact mem_insert.mpr (Or.inl he)
      by_cases hl : x ≤ 272
      · exact mem_insert.mpr (Or.inr (mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)))
      have hne : x ≠ 273 := by intro he; subst x; exact hmid hx
      exact mem_insert.mpr (Or.inr (mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)))
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ht
      · rcases mem_union.mp hx with hx | hx <;> exact (mem_filter.mp hx).1
  have hc : ∀ x ∈ C, 1 ≤ x ∧ x ≤ 272 := by
    intro x hx
    exact ⟨(hB x (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hh : ∀ x ∈ H, 274 ≤ x ∧ x ≤ 545 := by
    intro x hx
    exact (mem_filter.mp hx).2
  have hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+b=z) ∨
      (∃ a ∈ insert 546 (C ∪ H), ∃ b ∈ insert 546 (C ∪ H), a+z=b) := by
    intro z hz
    have hzi := mem_Icc.mp (mem_sdiff.mp hz).1
    have hnot : z ∉ B := by
      intro hzB
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzB,hzi⟩)
    have hi := hmax z (by omega) (by omega) hnot
    rcases insertion_obstruction (fun x hx => (hB x hx).1) hs (show 1 ≤ z by omega) hi with
      ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩ | hd
    · exact Or.inl ⟨a,heq ▸ ha,b,heq ▸ hb,he⟩
    · exact Or.inr ⟨a,heq ▸ ha,b,heq ▸ hb,he⟩
    · have := (hB (2*z) hd).2
      omega
  exact TerminalGeometricCoverage546.coverage_bound C H hc hh hcover

open MixedPairCore TerminalSaturation546 TerminalClosure546 TerminalGrowth546

/-- A saturated word has no insertable missing terminal site. -/
theorem word_maximal {c : Word} (hs : Saturated c) :
    ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ terminal c → ¬ SF (insert z (terminal c)) := by
  intro z hz1 hz2 hnot hins
  rcases hs z hz1 hz2 with he | hblocked
  · exact hnot (mem_sites.mpr ⟨hz1,hz2,he⟩)
  · rcases hblocked with ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩ | hd
    · have hn := hins a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
      exact hn (by rw [he]; exact mem_insert_self _ _)
    · have hn := hins a (mem_insert_of_mem ha) z (mem_insert_self _ _)
      exact hn (by rw [he]; exact mem_insert_of_mem hb)
    · have hn := hins z (mem_insert_self _ _) z (mem_insert_self _ _)
      exact hn (by apply mem_insert_of_mem; simpa [two_mul] using hd)

/-- The combined geometric bound for a proper saturated six-color word. -/
theorem word_bound {c : Word} (hp : Proper 546 c) (hs : Saturated c) :
    let C := (terminal c).filter (· ≤ 272)
    let H := (terminal c).filter (fun x => 274 ≤ x ∧ x ≤ 545)
    let L := C.filter (· ≤ 135)
    let U := C.filter (fun x => 136 ≤ x ∧ x ≤ 272)
    (272-H.card) + (badPairs C L).card +
      (∑ x ∈ L, (H.card - (272 - 2*x))) +
      (∑ x ∈ U, (H.card - 2*(272-x))) + Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 := by
  exact set_bound (terminal c) (terminal_bounds c) (mem_terminal c)
    (sf_terminal hp) (word_maximal hs)

end ClassicalSchur.TerminalGeometricSaturated546
