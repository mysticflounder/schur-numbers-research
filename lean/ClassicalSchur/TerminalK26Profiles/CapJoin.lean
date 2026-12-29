/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.CapCount
import ClassicalSchur.TerminalK26Profiles.CapArithmetic
import ClassicalSchur.TerminalK26Profiles.CapUpper
import ClassicalSchur.TerminalK26Profiles.CapPoint
import ClassicalSchur.TerminalK26Profiles.CapLower

namespace Capacity26
open Finset

private theorem narrow (A : Finset ℕ) (p : ℕ) (hp : p ≤ 1) :
    occ A (if p=1 then 0 else 3) + occ A (if p=1 then 1 else 4) =
      (A.filter fun x => x < 273 ∧ x%2=p).card := by
  have h := card_filter_add_card_filter_not
    (s := (A.filter fun x => x < 273 ∧ x%2=p)) (fun x => x ≤ 135)
  rw [filter_filter, filter_filter] at h
  unfold occ
  refine Eq.trans (congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_)) h
  all_goals
    ext x
    rw [mem_filter, mem_filter]
    apply and_congr_right
    intro _
    unfold tag
    split_ifs <;> constructor <;> intro H <;> first | contradiction | omega

private theorem wide (A : Finset ℕ) (p : ℕ) (hp : p ≤ 1) (hm : 273 ∉ A) :
    occ A (if p=1 then 2 else 5) =
      (A.filter fun x => 273 < x ∧ x%2=p).card := by
  unfold occ
  apply congrArg Finset.card
  ext x
  by_cases hx : x ∈ A
  · have : x ≠ 273 := by rintro rfl; contradiction
    rw [mem_filter, mem_filter]
    apply and_congr_right
    intro _
    unfold tag
    split_ifs <;> constructor <;> intro H <;> first | contradiction | omega
  · simp only [mem_filter, hx, false_and]

theorem keepSound (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hmid : 273 ∉ B) (hcard : B.card = 26)
    (hcov : ∀ z : ℕ, 1 ≤ z → z ≤ 545 → z ≠ 273 → Covered B z)
    (q r s : ℕ) (hq : q ≤ 14) (hlo : 1 ≤ q) (hr : r ≤ 25 - q) (hs : s ≤ q)
    (hne : r + s ≠ 19)
    (hr' : ((B.erase 546).filter fun x => x < 273 ∧ x % 2 = 1).card = r)
    (ha' : ((B.erase 546).filter fun x => x < 273 ∧ x % 2 = 0).card = 25 - q - r)
    (hs' : ((B.erase 546).filter fun x => 273 < x ∧ x % 2 = 1).card = s)
    (hb' : ((B.erase 546).filter fun x => 273 < x ∧ x % 2 = 0).card = q - s) :
    (q,r,s) ∈ remaining := by
  let A := B.erase 546
  have hm : 273 ∉ A := fun h => hmid (mem_erase.mp h).2
  have hc : A.card = 25 := by rw [show A = B.erase 546 from rfl, card_erase_of_mem h546, hcard]
  have inA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273 := by
    intro x hx
    obtain ⟨h, h'⟩ := mem_erase.mp hx
    have hy := hB x h'
    exact ⟨hy.1, by omega, fun e => hmid (e ▸ h')⟩
  refine conditions (occ A) q r s hq hlo hr hs hne
    ((narrow A 1 le_rfl).trans hr') ((narrow A 0 (by decide)).trans ha')
    ((wide A 1 le_rfl hm).trans hs') ((wide A 0 (by decide) hm).trans hb') ?_
  intro h p hp
  have hu := upper A h p (fun x hx => first_ok h p x hp (inA x hx))
    (fun x hx y hy => second_ok h p x y hp (inA x hx) (inA y hy))
  rw [hc] at hu
  exact (Nat.add_le_add_right (need B hB hcov h p hp) _).trans hu

end Capacity26
