/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalTwo546

/-! If neither central site has the terminal colour, the forced central split
is additional to the splits forced by the terminal sites. -/

namespace ClassicalSchur.TerminalCenter546

open Finset MixedPairCore TerminalSaturation546 TerminalClosure546
open ObstructionClosure546

theorem terminal_card_le_splits_of_center {c : Word} (hc : Proper 546 c)
    (ha : c 182 ≠ c 546) (hb : c 364 ≠ c 546) :
    (terminal c).card ≤ (mixedLabels c).length := by
  classical
  let A := terminal c
  let B := A.erase 546
  have htop : 546 ∈ A := mem_terminal c
  have hinj : (B.image (rep 546)).card = B.card := by
    apply card_image_of_injOn
    intro a ha' b hb' he
    have ⟨an, am⟩ := mem_erase.mp ha'
    have ⟨bn, bm⟩ := mem_erase.mp hb'
    obtain ⟨a1, a2, ac⟩ := mem_sites.mp am
    obtain ⟨b1, b2, bc⟩ := mem_sites.mp bm
    unfold rep at he
    by_contra hn
    have hab : a + b = 546 := by omega
    exact hc a b a1 b1 (by omega) ⟨ac.trans bc.symm, by rwa [hab]⟩
  have hcenter : 182 ∈ (mixedLabels c).toFinset := by
    apply List.mem_toFinset.mpr
    apply mem_mixedLabels.mpr
    refine ⟨by decide, by decide, ?_⟩
    intro h
    exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl, h⟩
  have hn : 182 ∉ B.image (rep 546) := by
    intro h
    obtain ⟨a, ha', he⟩ := mem_image.mp h
    have ham := (mem_erase.mp ha').2
    obtain ⟨a1, a2, ac⟩ := mem_sites.mp ham
    unfold rep at he
    have : a = 182 ∨ a = 364 := by omega
    rcases this with rfl | rfl
    · exact ha ac
    · exact hb ac
  have hsub : insert 182 (B.image (rep 546)) ⊆ (mixedLabels c).toFinset := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hcenter
    · obtain ⟨a, ha', rfl⟩ := mem_image.mp hz
      have ⟨an, am⟩ := mem_erase.mp ha'
      obtain ⟨a1, a2, ac⟩ := mem_sites.mp am
      apply List.mem_toFinset.mpr
      exact ClassicalSchur.Reflection546.endpoint_colour_is_mixed hc a1 (by omega) ac
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hn, hinj, card_erase_of_mem htop] at hle
  have hlist : (mixedLabels c).toFinset.card ≤ (mixedLabels c).length := by
    induction (mixedLabels c) with
    | nil => simp
    | cons a l ih =>
      simpa only [List.toFinset_cons, List.length_cons] using
        (card_insert_le a l.toFinset).trans (Nat.succ_le_succ ih)
  change A.card ≤ _
  omega

/-- To exclude the large branch it suffices to handle the two centre cases.
When both centre sites avoid the terminal colour, the stronger split count
is available. -/
theorem large_of_center_cases
    (hfree : ∀ d : Word, Proper 546 d → Normal d →
      26 ≤ (terminal d).card → d 182 ≠ d 546 → d 364 ≠ d 546 →
      26 ≤ (mixedLabels d).length → False)
    (hhit : ∀ d : Word, Proper 546 d → Normal d →
      26 ≤ (terminal d).card → (d 182 = d 546 ∨ d 364 = d 546) →
      25 ≤ (mixedLabels d).length → False) :
    TerminalTwo546.Large := by
  intro d hd hn hk hs
  by_cases ha : d 182 = d 546
  · exact hhit d hd hn hk (Or.inl ha) hs
  by_cases hb : d 364 = d 546
  · exact hhit d hd hn hk (Or.inr hb) hs
  exact hfree d hd hn hk ha hb (hk.trans (terminal_card_le_splits_of_center hd ha hb))

end ClassicalSchur.TerminalCenter546
