/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalGeometricSaturated546

/-!
Individual low-site geometric deficit bounds and four profile exclusions for
maximal sum-free subsets of `[1,546]` containing 546. The results do not assume
that the complement admits a coloring.
-/

namespace ClassicalSchur.TerminalGeometricProfiles546
open Finset TerminalInsert546 TerminalGeometricSaturated546 TerminalLowPairDeficit546

def siteDeficit (h x : ℕ) : ℕ :=
  if x ≤ 135 then h - (272 - 2*x) else h - 2*(272-x)

set_option maxRecDepth 4096 in
/-- Each low site contributes at most the entire combined blocker budget. -/
theorem site_bound (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    {x : ℕ} (hx : x ∈ B) (hxlo : x ≤ 272) :
    let C := B.filter (· ≤ 272)
    let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
    let L := C.filter (· ≤ 135)
    (272-H.card) + siteDeficit H.card x + Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 := by
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  let L := C.filter (· ≤ 135)
  let U := C.filter (fun c => 136 ≤ c ∧ c ≤ 272)
  have hxC : x ∈ C := mem_filter.mpr ⟨hx,hxlo⟩
  have hb := set_bound B hB ht hs hmax
  change (272-H.card) + (badPairs C L).card +
    (∑ c ∈ L, (H.card - (272 - 2*c))) +
    (∑ c ∈ U, (H.card - 2*(272-c))) + Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 at hb
  change (272-H.card) + siteDeficit H.card x + Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2
  by_cases hsmall : x ≤ 135
  · have hm : x ∈ L := mem_filter.mpr ⟨hxC,hsmall⟩
    have hle : H.card - (272 - 2*x) ≤ ∑ c ∈ L, (H.card - (272 - 2*c)) :=
      single_le_sum (f := fun c => H.card - (272 - 2*c)) (fun _ _ => Nat.zero_le _) hm
    simp [siteDeficit,hsmall]
    omega
  · have hm : x ∈ U := mem_filter.mpr ⟨hxC, by omega⟩
    have hle : H.card - 2*(272-x) ≤ ∑ c ∈ U, (H.card - 2*(272-c)) :=
      single_le_sum (f := fun c => H.card - 2*(272-c)) (fun _ _ => Nat.zero_le _) hm
    simp [siteDeficit,hsmall]
    omega

/-- A terminal set splits into its low and high sites and the endpoint 546. -/
theorem set_card_partition (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B) :
    B.card = 1 + (B.filter (· ≤ 272)).card +
      (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card := by
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  have hmid : 273 ∉ B := by
    intro hm
    exact hs 273 hm 273 hm (by simpa using ht)
  have heq : B = insert 546 (C ∪ H) := by
    ext x
    constructor
    · intro hx
      have hx' := hB x hx
      by_cases he : x = 546
      · exact mem_insert.mpr (Or.inl he)
      by_cases hl : x ≤ 272
      · exact mem_insert.mpr (Or.inr (mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)))
      have hm : x ≠ 273 := by intro he; subst x; exact hmid hx
      exact mem_insert.mpr (Or.inr (mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)))
    · intro hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ht
      · rcases mem_union.mp hx with hx | hx <;> exact (mem_filter.mp hx).1
  have hdis : Disjoint C H := by
    apply disjoint_left.mpr
    intro x hx hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have htop : 546 ∉ C ∪ H := by
    intro hm
    rcases mem_union.mp hm with hm | hm
    · have := (mem_filter.mp hm).2
      omega
    · have := (mem_filter.mp hm).2
      omega
  change B.card = 1 + C.card + H.card
  rw [heq, card_insert_of_notMem htop, card_union_of_disjoint hdis]
  omega

/-- The two profiles with the tighter excluded ranges. -/
theorem exclude_132_268 (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hprofile :
      (B.card = 25 ∧ (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card = 13 ∧
        ((B.filter (· ≤ 272)).filter (· ≤ 135)).card = 4) ∨
      (B.card = 26 ∧ (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card = 16 ∧
        ((B.filter (· ≤ 272)).filter (· ≤ 135)).card = 5))
    {x : ℕ} (hx : x ∈ B) (hrange : (132 ≤ x ∧ x ≤ 135) ∨ (268 ≤ x ∧ x ≤ 272)) : False := by
  have hxlo : x ≤ 272 := by omega
  have hb := site_bound B hB ht hs hmax hx hxlo
  have hp := set_card_partition B hB ht hs
  dsimp only at hb
  rcases hprofile with ⟨hk,hh,hl⟩ | ⟨hk,hh,hl⟩
  · have hm : (B.filter (· ≤ 272)).card = 11 := by omega
    rw [hh,hm,hl] at hb
    by_cases hsmall : x ≤ 135 <;> norm_num [siteDeficit,hsmall,Nat.choose] at hb <;> omega
  · have hm : (B.filter (· ≤ 272)).card = 9 := by omega
    rw [hh,hm,hl] at hb
    by_cases hsmall : x ≤ 135 <;> norm_num [siteDeficit,hsmall,Nat.choose] at hb <;> omega

/-- The other two profiles forbid the smaller corresponding ranges. -/
theorem exclude_133_269 (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hprofile :
      (B.card = 25 ∧ (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card = 12 ∧
        ((B.filter (· ≤ 272)).filter (· ≤ 135)).card = 3) ∨
      (B.card = 26 ∧ (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card = 15 ∧
        ((B.filter (· ≤ 272)).filter (· ≤ 135)).card = 4))
    {x : ℕ} (hx : x ∈ B) (hrange : (133 ≤ x ∧ x ≤ 135) ∨ (269 ≤ x ∧ x ≤ 272)) : False := by
  have hxlo : x ≤ 272 := by omega
  have hb := site_bound B hB ht hs hmax hx hxlo
  have hp := set_card_partition B hB ht hs
  dsimp only at hb
  rcases hprofile with ⟨hk,hh,hl⟩ | ⟨hk,hh,hl⟩
  · have hm : (B.filter (· ≤ 272)).card = 12 := by omega
    rw [hh,hm,hl] at hb
    by_cases hsmall : x ≤ 135 <;> norm_num [siteDeficit,hsmall,Nat.choose] at hb <;> omega
  · have hm : (B.filter (· ≤ 272)).card = 10 := by omega
    rw [hh,hm,hl] at hb
    by_cases hsmall : x ≤ 135 <;> norm_num [siteDeficit,hsmall,Nat.choose] at hb <;> omega

end ClassicalSchur.TerminalGeometricProfiles546
