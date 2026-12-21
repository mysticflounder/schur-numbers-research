/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalGeometricProfiles546
import ClassicalSchur.TerminalLowPairBounds546

/-! Low-site profile exclusions for arbitrary maximal terminal sum-free sets. -/
namespace ClassicalSchur.TerminalGeometricLowProfiles546
open Finset TerminalInsert546 TerminalGeometricSaturated546 TerminalGeometricProfiles546
  TerminalLowPairDeficit546

set_option maxRecDepth 4096 in
/-- The low-pair deficit alone fits within the total blocker budget. -/
theorem pair_budget (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B)) :
    let C := B.filter (· ≤ 272)
    let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
    let L := C.filter (· ≤ 135)
    (272-H.card) + (badPairs C L).card + Nat.choose (L.card+1) 2 ≤
      C.card + H.card*(C.card+L.card) + Nat.choose (C.card+1) 2 := by
  have hb := set_bound B hB ht hs hmax
  dsimp only at hb ⊢
  omega

/-- Each small site forces a number of bad unordered low pairs. -/
theorem low_site_deficit (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) {x : ℕ} (hx : x ∈ B)
    (hx135 : x ≤ 135) :
    let C := B.filter (· ≤ 272)
    let L := C.filter (· ≤ 135)
    (C.card - L.card) - (x-1) ≤ (badPairs C L).card := by
  let C := B.filter (· ≤ 272)
  let L := C.filter (· ≤ 135)
  have hLC : L ⊆ C := filter_subset _ _
  have hc : ∀ z ∈ C, z ≤ 272 := fun _ hz => (mem_filter.mp hz).2
  have hlarge : ∀ z ∈ C \ L, 136 ≤ z := by
    intro z hz
    have hzC := (mem_sdiff.mp hz).1
    have hzL := (mem_sdiff.mp hz).2
    have hn : ¬ z ≤ 135 := by intro h; exact hzL (mem_filter.mpr ⟨hzC,h⟩)
    omega
  have hxL : x ∈ L := mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by omega⟩,hx135⟩
  have h := single_small_deficit C L hLC hc hlarge hxL (hB x hx).1 hx135
  rw [card_sdiff_of_subset hLC] at h
  exact h

/-- The two 25-site profiles forbid their respective initial low intervals. -/
theorem exclude_small_25 (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hk : B.card = 25) {x : ℕ} (hx : x ∈ B)
    (hprofile :
      ((B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card = 13 ∧
        ((B.filter (· ≤ 272)).filter (· ≤ 135)).card = 4 ∧ x ≤ 4) ∨
      ((B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card = 12 ∧
        ((B.filter (· ≤ 272)).filter (· ≤ 135)).card = 3 ∧ x ≤ 5)) : False := by
  have hx135 : x ≤ 135 := by rcases hprofile with h | h <;> omega
  have hp := set_card_partition B hB ht hs
  have hb := pair_budget B hB ht hs hmax
  have hd := low_site_deficit B hB hx hx135
  dsimp only at hb hd
  rcases hprofile with ⟨hh,hl,hxle⟩ | ⟨hh,hl,hxle⟩
  · have hm : (B.filter (· ≤ 272)).card = 11 := by omega
    rw [hh,hm,hl] at hb
    rw [hm,hl] at hd
    norm_num [Nat.choose] at hb hd
    omega
  · have hm : (B.filter (· ≤ 272)).card = 12 := by omega
    rw [hh,hm,hl] at hb
    rw [hm,hl] at hd
    norm_num [Nat.choose] at hb hd
    omega

/-- Sites 1 and 3 contribute distinct low-pair deficits. -/
theorem one_three_deficit (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (h1 : 1 ∈ B) (h3 : 3 ∈ B) :
    let C := B.filter (· ≤ 272)
    let L := C.filter (· ≤ 135)
    (C.card - L.card) + ((C.card - L.card) - 2) ≤ (badPairs C L).card := by
  let C := B.filter (· ≤ 272)
  let L := C.filter (· ≤ 135)
  let R := C \ L
  have hLC : L ⊆ C := filter_subset _ _
  have hc : ∀ x ∈ C, x ≤ 272 := fun _ hx => (mem_filter.mp hx).2
  have hlarge : ∀ x ∈ C \ L, 136 ≤ x := by
    intro x hx
    have hxC := (mem_sdiff.mp hx).1
    have hxL := (mem_sdiff.mp hx).2
    have hn : ¬ x ≤ 135 := by intro h; exact hxL (mem_filter.mpr ⟨hxC,h⟩)
    omega
  have hsmall : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 135 := by
    intro x hx
    exact ⟨(hB x (mem_filter.mp (mem_filter.mp hx).1).1).1, (mem_filter.mp hx).2⟩
  have hsum := summed_small_deficit C L hLC hc hlarge hsmall
  let S : Finset ℕ := {1,3}
  have hsub : S ⊆ L := by
    intro x hx
    simp only [S, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,by decide⟩,by decide⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3,by decide⟩,by decide⟩
  have htwo : (∑ x ∈ S, (R.card - (x-1))) ≤ ∑ x ∈ L, (R.card - (x-1)) :=
    sum_le_sum_of_subset hsub
  have hr : R.card = C.card - L.card := card_sdiff_of_subset hLC
  change (C.card - L.card) + ((C.card - L.card) - 2) ≤ (badPairs C L).card
  simp [S,hr] at htwo
  change (∑ x ∈ L, (R.card - (x-1))) ≤ (badPairs C L).card at hsum
  rw [hr] at hsum
  omega

/-- In the 26-site profile with 15 high sites and four small sites,
    sites 1 and 3 cannot both occur. -/
theorem exclude_one_three_26 (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hk : B.card = 26)
    (hh : (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card = 15)
    (hl : ((B.filter (· ≤ 272)).filter (· ≤ 135)).card = 4)
    (h1 : 1 ∈ B) (h3 : 3 ∈ B) : False := by
  have hp := set_card_partition B hB ht hs
  have hb := pair_budget B hB ht hs hmax
  have hd := one_three_deficit B hB h1 h3
  dsimp only at hb hd
  have hm : (B.filter (· ≤ 272)).card = 10 := by omega
  rw [hh,hm,hl] at hb
  rw [hm,hl] at hd
  norm_num [Nat.choose] at hb hd
  omega

end ClassicalSchur.TerminalGeometricLowProfiles546
