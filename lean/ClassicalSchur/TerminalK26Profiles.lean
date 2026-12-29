/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Nominal
import ClassicalSchur.TerminalNo710
import ClassicalSchur.TerminalK26Q14No106

namespace Capacity26
open Finset ClassicalSchur
open ClassicalSchur.TerminalInsert546 ClassicalSchur.TerminalSaturation546
open ClassicalSchur.TerminalK26Coverage

def screened : List (ℕ × ℕ × ℕ) :=
  remaining.filter fun t => decide (t ≠ (14,7,10) ∧ t ≠ (14,10,6))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem count_screened : screened.length = 1098 := by decide +kernel

theorem maximal1098 (B : Finset ℕ) (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ SF A) B) :
    screened.length = 1098 ∧ ∃ q r s, (q,r,s) ∈ screened ∧ Profile B q r s := by
  obtain ⟨_, q,r,s,ht,hp⟩ := maximal1100 B h546 hcard hm
  refine ⟨count_screened,q,r,s,List.mem_filter.mpr ⟨ht,decide_eq_true ?_⟩,hp⟩
  constructor
  · rintro h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    exact Terminal710.noMaximal710 B h546 hm hp
  · rintro h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    exact TerminalK26Q14.noMaximal106 B h546 hm hp

/-- The same list covers the terminal class of every saturated proper six-colouring of `[1, 546]`
whose terminal class has 26 members. -/
theorem saturated1098 {d : Word} (hd : MixedPairCore.Proper 546 d) (hs : Saturated d)
    (hcard : (TerminalClosure546.terminal d).card = 26) :
    screened.length = 1098 ∧
      ∃ q r s, (q,r,s) ∈ screened ∧ Profile (TerminalClosure546.terminal d) q r s :=
  maximal1098 _ (TerminalClosure546.mem_terminal d) hcard (saturated_terminal_maximal hd hs)

end Capacity26
