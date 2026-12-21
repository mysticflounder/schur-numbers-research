/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalMultiples546
import ClassicalSchur.TerminalGrowth546

/-! A high-site cap conditional on the open five-colour input. -/

namespace ClassicalSchur.TerminalHighCap546
open Finset TerminalSaturation546 TerminalGrowth546 TerminalClosure546 MixedPairCore

/-- A subset of 272 consecutive sites with no two sites at distance `c` has
at most 181 members when `1 ≤ c ≤ 161`. -/
private theorem capacity (H : Finset ℕ) (c : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 161)
    (hbound : H ⊆ Icc 274 545)
    (hsep : ∀ x ∈ H, x + c ∉ H) : H.card ≤ 181 := by
  classical
  by_cases hs : c ≤ 90
  · let K := H.image (· + c)
    -- When c ≤ 90, the disjoint sets H and H+c fit in 272+c sites.
    have hK : K.card = H.card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
    have hd : Disjoint H K := by
      apply disjoint_left.mpr
      intro x hx hk
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
      exact hsep y hy hx
    have hu : H ∪ K ⊆ Icc 274 (545+c) := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · have h := mem_Icc.mp (hbound hx); exact mem_Icc.mpr (by omega)
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        have h := mem_Icc.mp (hbound hy); exact mem_Icc.mpr (by omega)
    have hn := card_le_card hu
    rw [card_union_of_disjoint hd, hK, Nat.card_Icc] at hn
    omega
  · let f : ℕ → ℕ := fun x => if x < 274+c then x else if x < 274+2*c then x-c else x
    -- Otherwise inject the middle block into its predecessor block. The
    -- image lies in the two outer blocks, whose combined size is at most 181.
    let K := H.image f
    have hf : Set.InjOn f H := by
      intro x hx y hy he
      have xb := mem_Icc.mp (hbound hx)
      have yb := mem_Icc.mp (hbound hy)
      dsimp [f] at he
      split_ifs at he <;> try omega
      all_goals
        exfalso
        have hxy : y = x+c ∨ x = y+c := by omega
        rcases hxy with hxy | hxy
        · exact hsep x hx (by simpa [hxy] using hy)
        · exact hsep y hy (by simpa [hxy] using hx)
    have hK : K.card = H.card := card_image_of_injOn hf
    have hu : K ⊆ Icc 274 (273+c) ∪ Icc (274+2*c) 545 := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have xb := mem_Icc.mp (hbound hx)
      dsimp [f]
      split_ifs <;> simp only [mem_union, mem_Icc] <;> omega
    have hn := (card_le_card hu).trans (card_union_le _ _)
    rw [hK, Nat.card_Icc, Nat.card_Icc] at hn
    omega

/-- Conditional on `NoFive`, at most 181 sites in [274,545] have the
colour of 546. No saturation or ordering assumption is needed. -/
theorem high_card_le_181 {d : Word} (hd : Proper 546 d) (hfive : NoFive) :
    ((terminal d) ∩ Icc 274 545).card ≤ 181 := by
  obtain ⟨c,hc,hc',hcol⟩ := TerminalMultiples546.terminal_in_scaled_prefix hd hfive
    (d := 1) (by decide) (by decide)
  have hcol' : d c = d 546 := by simpa using hcol
  have hct : c ∈ terminal d := by
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), hcol'⟩
  apply capacity _ c hc hc' (inter_subset_right)
  intro x hx hxc
  have hx' : x ∈ terminal d := (mem_inter.mp hx).1
  have hxc' : x+c ∈ terminal d := (mem_inter.mp hxc).1
  exact sf_terminal hd x hx' c hct hxc'

end ClassicalSchur.TerminalHighCap546
