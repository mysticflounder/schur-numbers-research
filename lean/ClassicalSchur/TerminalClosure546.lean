/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalCapacity546
import ClassicalSchur.TerminalEnergy546
import ClassicalSchur.TerminalCos546
import ClassicalSchur.TerminalWeight546
import ClassicalSchur.SixClosure

/-!
# Reduction to ordered, saturated colourings with at least 24 split pairs

See `research/obstruction-closure-matrix/terminal-saturation.md`. The cosine weight
supplies the bound on the terminal class directly, without a histogram
certificate. The exclusion of the ordered representatives remains open.
-/

namespace ClassicalSchur.TerminalClosure546

open TerminalSaturation546 ObstructionClosure546

abbrev terminal (d : Word) := sites d (d 546)

theorem terminal_bounds (d : Word) (x : ℕ) (hx : x ∈ terminal d) :
    1 ≤ x ∧ x ≤ 546 :=
  Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1

theorem mem_terminal (d : Word) : 546 ∈ terminal d :=
  mem_sites.mpr ⟨by decide, le_rfl, rfl⟩

private theorem size_of_budget {n : ℕ} {s : ℝ} (hs : 648.25 < s)
    (hb : 2*s ≤ 2*(n : ℝ)^2 + 6*(n : ℝ) + 1/2) : 25 ≤ n := by
  by_contra hsmall
  have hk : (n : ℝ) ≤ 24 := by exact_mod_cast (show n ≤ 24 by omega)
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith

-- Comparing the concrete sums on the 546-site interval unfolds Nat recursion.
set_option maxRecDepth 4096 in
/-- All covering sets containing 546 have size at least 25. -/
theorem lower (A : Finset ℕ) (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 546) (h546 : 546 ∈ A)
    (hcover : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ A ∨
      (∃ a ∈ A, ∃ b ∈ A, a + b = z) ∨
      (∃ a ∈ A, ∃ b ∈ A, a + z = b) ∨ 2*z ∈ A) :
    25 ≤ A.card := by
  have h := TerminalWeight546.cover TerminalCos546.w
    (fun n => sub_nonneg.mpr (Real.cos_le_one _)) (by simp [TerminalCos546.w])
    TerminalCos546.half A hA h546 hcover
  have hb := h.trans (TerminalEnergy546.budget (Real.pi / 364) A)
  exact size_of_budget (s := ∑ x ∈ Finset.Icc 1 546, TerminalCos546.w x)
    TerminalCos546.target hb

theorem terminal_min {d : Word} (hs : Saturated d) : 25 ≤ (terminal d).card := by
  apply lower _ (terminal_bounds d) (mem_terminal d)
  intro z hz hu
  rcases hs z hz hu with he | hb
  · exact Or.inl (mem_sites.mpr ⟨hz, hu, he⟩)
  · exact Or.inr hb

/-- Terminal saturation alone preserves every split and forces at least 24. -/
theorem preserving {c : Word} (hc : MixedPairCore.Proper 546 c) :
    ∃ d : Word, MixedPairCore.Proper 546 d ∧ Saturated d ∧
      mixedLabels c ⊆ mixedLabels d ∧ 24 ≤ (mixedLabels d).length := by
  obtain ⟨d, hd, _, hs, _, keep⟩ := terminal_representative hc
  refine ⟨d, hd, hs, keep, ?_⟩
  have hcard := terminal_min hs
  have hsplit := terminal_card_le_splits hd
  change (terminal d).card ≤ _ at hsplit
  omega

/-- Order the remaining five colours by label after saturating the terminal colour. -/
def Normal (d : Word) : Prop :=
  Saturated d ∧ Ordered d ((List.finRange 6).erase (d 546))

/-- Ordering retains every terminal site. Other splits have no preservation guarantee. -/
theorem normalized {c : Word} (hc : MixedPairCore.Proper 546 c) :
    ∃ d : Word, MixedPairCore.Proper 546 d ∧ d 546 = c 546 ∧
      terminal c ⊆ terminal d ∧ Normal d ∧
      25 ≤ (terminal d).card ∧ 24 ≤ (mixedLabels d).length := by
  obtain ⟨e, he, heL, hs, hsub, _⟩ := terminal_representative hc
  let ps := (List.finRange 6).erase (e 546)
  have hn : ps.Nodup := (List.nodup_finRange 6).erase _
  have hL : e 546 ∉ ps := (List.nodup_finRange 6).not_mem_erase
  obtain ⟨d, hd, hord, hout⟩ := ordered_representative ps e hn he
  have hk (z : ℕ) (hz : e z = e 546) : d z = e 546 :=
    (hout z (by rwa [hz])).trans hz
  have hdL := hk 546 rfl
  have hs' : Saturated d := by
    intro z hz hz'
    rw [hdL]
    rcases hs z hz hz' with heq | hb
    · exact Or.inl (hk z heq)
    · exact Or.inr (blocked_mono hk hb)
  have hcard := terminal_min hs'
  refine ⟨d, hd, hdL.trans heL, ?_, ⟨hs', ?_⟩, hcard, ?_⟩
  · intro x hx
    obtain ⟨hl, hu, heq⟩ := mem_sites.mp (hsub hx)
    exact mem_sites.mpr ⟨hl, hu, (hk x heq).trans hdL.symm⟩
  · rw [hdL]
    exact hord
  · have hsplit := terminal_card_le_splits hd
    change (terminal d).card ≤ _ at hsplit
    omega

/-- The ordered representative exclusion is open. -/
def Exclusion : Prop :=
  ∀ d : Word, MixedPairCore.Proper 546 d → Normal d →
    25 ≤ (terminal d).card → 24 ≤ (mixedLabels d).length → False

theorem no_proper_of_exclusion (h : Exclusion) {c : Word} :
    ¬ MixedPairCore.Proper 546 c := by
  intro hc
  obtain ⟨d, hd, _, _, ho, hk, hs⟩ := normalized hc
  exact h d hd ho hk hs

theorem schurNumber_six_of_exclusion (h : Exclusion) : schurNumber 6 = 545 :=
  le_antisymm ((schurNumber_le_iff_noProper_succ 6 545).mpr
    (fun _ => no_proper_of_exclusion h)) schurNumber_six_lower

end ClassicalSchur.TerminalClosure546
