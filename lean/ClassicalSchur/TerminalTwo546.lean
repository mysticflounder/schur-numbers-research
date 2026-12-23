/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalCharge546
import ClassicalSchur.TerminalMatching546
import ClassicalSchur.TerminalGrowth546

/-!
# Two simultaneous insertions into a 24-site class containing 546

See `research/obstruction-closure-matrix/two-insertions.md`.
-/

namespace ClassicalSchur.TerminalTwo546
open Finset TerminalCos546 TerminalCharge546 TerminalInsert546 TerminalGrowth546
open TerminalSaturation546 TerminalClosure546 ObstructionClosure546

private theorem gap {s m p a b c d e : ℝ}
    (hs : 662 < s)
    (h : 2*s ≤ 2*p + (2*a+b+c) + 2*d - 2*e - m)
    (he : 2*a+c ≤ 1200.5)
    (hf : b/2 + d - e - m/2 + p ≤ 61.67) : False := by
  linarith

set_option maxRecDepth 4096 in
/-- There are two *compatible* insertions, irrespective of the other colours. -/
theorem two (B : Finset ℕ) (hk : B.card = 24) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (ht : 546 ∈ B) (hs : SF B) :
    ∃ x ∈ free B, ∃ y ∈ free B, x < y ∧ SF (insert x (insert y B)) := by
  by_contra hp
  have h := TerminalWeight546.cover_sharp w
    (fun n => sub_nonneg.mpr (Real.cos_le_one _)) (by simp [w])
    B hB ht (free B) (coverage B hB hs)
  have hm := TerminalMatching546.charge B (free B) hk ht hB hs
    (bounds B ht) (conflict B hp) f w endpoint base matched middle quarter TerminalSlack546.w_le
  simp only [f, sum_sub_distrib, sum_add_distrib, ← Finset.sum_div] at hm
  exact gap target_strong h (TerminalSlack546.energy B hk) hm

theorem grow24 {d : Word} (hd : MixedPairCore.Proper 546 d) (hk : (terminal d).card = 24) :
    ∃ e : Word, MixedPairCore.Proper 546 e ∧ (terminal e).card = 26 := by
  obtain ⟨x, hx, y, hy, hxy, hs⟩ := two (terminal d) hk (terminal_bounds d) (mem_terminal d)
    (sf_terminal hd)
  obtain ⟨hxI, hxn, _⟩ := mem_free.mp hx
  obtain ⟨hyI, hyn, _⟩ := mem_free.mp hy
  have sub : terminal d ⊆ insert x (insert y (terminal d)) :=
    fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have hb : insert x (insert y (terminal d)) ⊆ Icc 1 546 :=
    insert_subset hxI (insert_subset hyI (filter_subset _ _))
  obtain ⟨e, he, heq⟩ := grow hd sub hb hs
  refine ⟨e, he, ?_⟩
  rw [heq, card_insert_of_notMem (by simp [hxy.ne,hxn]), card_insert_of_notMem hyn, hk]

/-- Any smaller terminal class can first be enlarged to size 24. -/
theorem grow_small {d : Word} (hd : MixedPairCore.Proper 546 d)
    (hk : (terminal d).card ≤ 24) :
    ∃ e : Word, MixedPairCore.Proper 546 e ∧ (terminal e).card = 26 := by
  obtain ⟨c,hc,_,sub,_,hl,_⟩ := TerminalClosure546.normalized hd
  obtain ⟨B,hdB,hBc,hkB⟩ := exists_subsuperset_card_eq sub hk (by omega)
  have hB : B ⊆ Icc 1 546 := fun x hx => (mem_filter.mp (hBc hx)).1
  have hs : SF B := fun x hx y hy h =>
    sf_terminal hc x (hBc hx) y (hBc hy) (hBc h)
  obtain ⟨b,hb,hbe⟩ := grow hd hdB hB hs
  exact grow24 hb (by rw [hbe, hkB])

/-- All terminal members below the endpoint have blockers in every other colour. -/
def Rigid (d : Word) : Prop :=
  ∀ z ∈ terminal d, z ≠ 546 → ∀ i, i ≠ d 546 → Blocked d i z

theorem escape {d : Word} (hd : MixedPairCore.Proper 546 d)
    (hk : (terminal d).card = 25) (hr : ¬ Rigid d) :
    ∃ e : Word, MixedPairCore.Proper 546 e ∧ (terminal e).card = 26 := by
  unfold Rigid at hr
  push Not at hr
  obtain ⟨z,hz,hne,i,hi,hf⟩ := hr
  obtain ⟨c,hc,hc'⟩ := TerminalGrowth546.remove hd hz hne hi hf
  exact grow24 hc (by rw [hc', card_erase_of_mem hz, hk])

/-- The small branch has rigidity in all proper completions of the complement.
The large branch only needs to exclude ordered representatives. -/
def Small : Prop :=
  ∀ d : Word, MixedPairCore.Proper 546 d → Normal d →
    (terminal d).card = 25 → 24 ≤ (mixedLabels d).length →
    (∀ e : Word, MixedPairCore.Proper 546 e → (terminal e).card = 25 ∧ Rigid e) → False

def Large : Prop :=
  ∀ d : Word, MixedPairCore.Proper 546 d → Normal d →
    26 ≤ (terminal d).card → 25 ≤ (mixedLabels d).length → False

theorem no_large (h : Large) {c : Word} (hc : MixedPairCore.Proper 546 c)
    (hk : 26 ≤ (terminal c).card) : False := by
  obtain ⟨d,hd,_,hsub,ho,_,_⟩ := TerminalClosure546.normalized hc
  have k := hk.trans (card_le_card hsub)
  have hsplit := terminal_card_le_splits hd
  change (terminal d).card ≤ _ at hsplit
  exact h d hd ho k (by omega)

/-- This conclusion concerns every proper word, without any ordering hypothesis
on it. It is conditional on the exclusion of the large ordered representatives. -/
theorem rigid_all (hl : Large) (e : Word) (he : MixedPairCore.Proper 546 e) :
    (terminal e).card = 25 ∧ Rigid e := by
  have hk : (terminal e).card = 25 := by
    have upper : ¬ 26 ≤ (terminal e).card := no_large hl he
    have lower : ¬ (terminal e).card ≤ 24 := by
      intro h
      obtain ⟨c,hc,h26⟩ := grow_small he h
      exact no_large hl hc h26.ge
    omega
  refine ⟨hk, ?_⟩
  by_contra hr
  obtain ⟨c,hc,h26⟩ := escape he hk hr
  exact no_large hl hc h26.ge

/-- `Small` is proved in `TerminalNoSmall546`. `Large` remains open. -/
theorem schurNumber_six_of_two (hs : Small) (hl : Large) : schurNumber 6 = 545 := by
  apply TerminalClosure546.schurNumber_six_of_exclusion
  intro d hd ho _ hn
  exact hs d hd ho (rigid_all hl d hd).1 hn (rigid_all hl)

end ClassicalSchur.TerminalTwo546
