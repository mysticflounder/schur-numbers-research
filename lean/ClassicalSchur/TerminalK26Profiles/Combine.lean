/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.SweepProof
import ClassicalSchur.TerminalK26Profiles.Transfer
import ClassicalSchur.TerminalK26Profiles.Normalize
import ClassicalSchur.TerminalK26Profiles.Joins
import ClassicalSchur.TerminalK26Profiles.Bridge
import ClassicalSchur.TerminalK26Profiles.Orient

namespace OddAudit

open Finset

/-- Normalize the residues by dilation, then sort by their reduction modulo 13. -/
private theorem sorted_possible {b : List ℕ} (hb : b.length = 6) (hr : ∀ y ∈ b, y < 39)
    (h : Possible 39 b) :
    ∃ c : List ℕ, c.length = 6 ∧ (∀ y ∈ c, y < 39) ∧ Possible 39 c ∧
      Normal (c.map fun y => y % 13) ∧ (c.map fun y => y % 13).Pairwise (· ≤ ·) := by
  obtain ⟨c, hc, hr', hp, hn⟩ := normalize_odd hb hr h
  let le : ℕ → ℕ → Bool := fun x y => decide (x%13 ≤ y%13)
  have perm := (List.mergeSort_perm c le).symm
  refine ⟨c.mergeSort le, perm.length_eq.symm.trans hc, fun x hx =>
      hr' _ (perm.mem_iff.mpr hx), perm_odd perm hp,
      perm_normal (perm.map _) hn, List.pairwise_map.mpr ?_⟩
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have tot : ∀ a b, (le a b || le b a) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  exact (List.pairwise_mergeSort tr tot c).imp (fun {_ _} hxy => of_decide_eq_true hxy)

/-- Every possible six-entry list is rejected in one of the two finite tests. -/
theorem reject_odd {live : List (List ℕ)} (tiny : Ready live 5 13 [])
    (allHigh : ∀ b ∈ live, Higher [] b.reverse)
    {b : List ℕ} (hb : b.length = 6) (hr : ∀ y ∈ b, y < 39) (h : Possible 39 b) : False := by
  obtain ⟨c, hc, hr', hp, hn, hs⟩ := sorted_possible hb hr h
  obtain ⟨t, ht⟩ := tiny
  have proj := project_odd hr' hp
  have inLive := sweep_ok ht (by simpa using hc : (c.map fun y => y % 13).length = 6)
    (by intro z hz; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz; omega) hs hn proj
  obtain ⟨u, hu⟩ := allHigh _ inLive
  exact above_ok hu hr' rfl hp

theorem at_odd_partition {live : List (List ℕ)} (tiny : Ready live 5 13 [])
    (allHigh : ∀ b ∈ live, Higher [] b.reverse) : NoOddPartition := by
  intro X Y hx hy hX hY hxo hye census
  obtain ⟨a, b, ha, hb, hra, hrb, hw⟩ := orient_odd X Y hx hy hX hY hxo hye census
  exact reject_odd tiny allHigh hb hrb ⟨a, ha, hra, hw⟩

end OddAudit
