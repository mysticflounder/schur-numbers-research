/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SevenSplitBase
import ClassicalSchur.SevenSplitPaint
import ClassicalSchur.SevenSplitWeights
import Mathlib

/-! Wrapped monochromatic sums for the seven-colour split construction. -/
namespace ClassicalSchur.SevenSplitCount

open ClassicalSchur.MixedPairCore

/-- An unordered wrapped monochromatic sum. -/
def Wrap (c : ℕ → Fin 7) (x y : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ y ∧ y ≤ 545 ∧ 546 < x+y ∧
    c x = c y ∧ c y = c (x+y-546)

private theorem summand_split {c : ℕ → Fin 7} (hp : Proper 545 c)
    {x y : ℕ} (hx : x ≤ 545) (hy : y ≤ 545) (hw : 546 < x+y)
    (hxy : c x = c y) (hz : c y = c (x+y-546)) :
    c x ≠ c (546-x) := by
  intro he
  apply hp (546-x) (x+y-546) (by omega) (by omega) (by omega)
  rw [show 546-x+(x+y-546)=y by omega]
  exact ⟨he.symm.trans (hxy.trans hz), hz.symm⟩

/-- Any wrapped sum in a proper word uses two split summands. -/
theorem wrap_summands_split {c : ℕ → Fin 7} (hp : Proper 545 c)
    {x y : ℕ} (h : Wrap c x y) :
    c x ≠ c (546-x) ∧ c y ≠ c (546-y) := by
  obtain ⟨hx,hxy,hy,hw,he,hz⟩ := h
  exact ⟨summand_split hp (by omega) hy hw he hz,
    summand_split hp hy (by omega) (by omega) he.symm (by simpa [Nat.add_comm] using he.trans hz)⟩

/-- If split pairs carry the new colour exactly at their high endpoint, every
wrapped monochromatic sum uses two high endpoints and the new colour. -/
theorem wrap_high {c : ℕ → Fin 7} (hp : Proper 545 c)
    (hhi : ∀ p, 1 ≤ p → p ≤ 272 → c p ≠ c (546-p) → c (546-p) = 6)
    (hlo : ∀ p, 1 ≤ p → p ≤ 272 → c p ≠ c (546-p) → c p ≠ 6)
    {x y : ℕ} (h : Wrap c x y) :
    273 < x ∧ 273 < y ∧ c x = 6 ∧ c y = 6 ∧ c (x+y-546) = 6 := by
  have hs := wrap_summands_split hp h
  obtain ⟨hx,hxy,hy,hw,he,hz⟩ := h
  have hyhigh : 273 < y := by omega
  have hys : c (546-y) ≠ c (546-(546-y)) := by
    have h : 546-(546-y) = y := by omega
    rw [h]
    exact Ne.symm hs.2
  have hy6 : c y = 6 := by
    have := hhi (546-y) (by omega) (by omega) hys
    simpa only [show 546-(546-y)=y by omega] using this
  have hx6 : c x = 6 := he.trans hy6
  have hxhigh : 273 < x := by
    by_contra hnx
    have hne : x ≠ 273 := by
      intro e
      subst x
      exact hs.1 (by simp)
    exact (hlo x hx (by omega) hs.1) hx6
  exact ⟨hxhigh, hyhigh, hx6, hy6, hz.symm.trans hy6⟩

/-- The split labels of the construction. -/
def Label (k p : ℕ) : Prop := p = 182 ∨ (146-k ≤ p ∧ p ≤ 145)

/-- The output's representative in the lower half. -/
def outputLabel (p q : ℕ) : ℕ := min (p+q) (546-(p+q))

theorem label_bounds {k p : ℕ} (hk : k ≤ 36) (hp : Label k p) :
    110 ≤ p ∧ p ≤ 182 := by
  rcases hp with h | ⟨h,h'⟩ <;> omega

/-- Exact wrapped-sum classification, expressed only in terms of properties
of the painted word. -/
theorem wrap_iff {c : ℕ → Fin 7} {k : ℕ} {R : Finset ℕ}
    (hk : k ≤ 36) (hp : Proper 545 c)
    (hs : ∀ p, 1 ≤ p → p ≤ 272 → (c p ≠ c (546-p) ↔ Label k p))
    (hhi : ∀ p, 1 ≤ p → p ≤ 272 → c p ≠ c (546-p) → c (546-p) = 6)
    (hlo : ∀ p, 1 ≤ p → p ≤ 272 → c p ≠ c (546-p) → c p ≠ 6)
    (hout : ∀ z, 219 ≤ z → z ≤ 327 →
      (c z = 6 ↔ min z (546-z) ∈ R))
    (h182 : c 182 ≠ 6) {x y : ℕ} :
    Wrap c x y ↔ ∃ p q, Label k p ∧ Label k q ∧ p ≤ q ∧
      (p,q) ≠ (182,182) ∧ outputLabel p q ∈ R ∧ x = 546-q ∧ y = 546-p := by
  constructor
  · intro h
    have hg := wrap_high hp hhi hlo h
    have hsplit := wrap_summands_split hp h
    obtain ⟨hx,hxy,hy,hw,he,hz⟩ := h
    let p := 546-y
    let q := 546-x
    have hp1 : 1 ≤ p := by dsimp [p]; omega
    have hp2 : p ≤ 272 := by dsimp [p]; omega
    have hq1 : 1 ≤ q := by dsimp [q]; omega
    have hq2 : q ≤ 272 := by dsimp [q]; omega
    have hpy : 546-p = y := by dsimp [p]; omega
    have hqx : 546-q = x := by dsimp [q]; omega
    have hpl : Label k p := (hs p hp1 hp2).mp (by rw [hpy]; exact Ne.symm hsplit.2)
    have hql : Label k q := (hs q hq1 hq2).mp (by rw [hqx]; exact Ne.symm hsplit.1)
    have hpq : p ≤ q := by dsimp [p,q]; omega
    have hnot : (p,q) ≠ (182,182) := by
      intro e
      have ep : p = 182 := congrArg Prod.fst e
      have eq : q = 182 := congrArg Prod.snd e
      have : x+y-546=182 := by dsimp [p,q] at ep eq; omega
      exact h182 (by simpa [this] using hg.2.2.2.2)
    have hpbd := label_bounds hk hpl
    have hqbd := label_bounds hk hql
    have hsum : p+q ≤ 327 := by
      have hd : ¬(p=182 ∧ q=182) := fun hh => hnot (Prod.ext hh.1 hh.2)
      rcases hpl with hp' | hp' <;> rcases hql with hq' | hq' <;> omega
    have hzband : 219 ≤ x+y-546 ∧ x+y-546 ≤ 327 := by dsimp [p,q] at *; omega
    have htarget : outputLabel p q = min (x+y-546) (546-(x+y-546)) := by
      have hz1 : x+y-546 = 546-(p+q) := by dsimp [p,q]; omega
      have hz2 : 546-(x+y-546) = p+q := by dsimp [p,q]; omega
      rw [hz2,hz1,Nat.min_comm]
      rfl
    have hR := (hout (x+y-546) hzband.1 hzband.2).mp hg.2.2.2.2
    refine ⟨p,q,hpl,hql,hpq,hnot,?_,hqx.symm,hpy.symm⟩
    simpa only [htarget] using hR
  · rintro ⟨p,q,hpl,hql,hpq,hnot,hR,rfl,rfl⟩
    have hpbd := label_bounds hk hpl
    have hqbd := label_bounds hk hql
    have hsum : p+q ≤ 327 := by
      have hd : ¬(p=182 ∧ q=182) := fun hh => hnot (Prod.ext hh.1 hh.2)
      rcases hpl with hp' | hp' <;> rcases hql with hq' | hq' <;> omega
    have hpl' : Label k p := by assumption
    have hql' : Label k q := by assumption
    have cp := hhi p (by omega) (by omega) ((hs p (by omega) (by omega)).mpr hpl')
    have cq := hhi q (by omega) (by omega) ((hs q (by omega) (by omega)).mpr hql')
    have ht : outputLabel p q = min ((546-q)+(546-p)-546)
        (546-((546-q)+(546-p)-546)) := by
      have hz1 : (546-q)+(546-p)-546 = 546-(p+q) := by omega
      have hz2 : 546-((546-q)+(546-p)-546) = p+q := by omega
      rw [hz2,hz1,Nat.min_comm]
      rfl
    have hz : c ((546-q)+(546-p)-546) = 6 := by
      apply (hout _ (by omega) (by omega)).mpr
      simpa only [← ht] using hR
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · exact cq.trans cp.symm
    · exact cp.trans hz.symm

/-- Finite set of unordered modular sums of a word. -/
noncomputable def wrapPairs (c : ℕ → Fin 7) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 545) ×ˢ (Finset.Icc 1 545)).filter
    fun z => Wrap c z.1 z.2

/-- The labelled pairs whose output representatives were selected. -/
def selectedPairs (k : ℕ) (R : Finset ℕ) : Finset (ℕ × ℕ) :=
  (((insert 182 (Finset.Icc (146-k) 145)) ×ˢ
      (insert 182 (Finset.Icc (146-k) 145))).filter fun z =>
        z.1 ≤ z.2 ∧ z ≠ (182,182)).filter fun z => outputLabel z.1 z.2 ∈ R

theorem mem_wrapPairs {c : ℕ → Fin 7} {x y : ℕ} :
    (x,y) ∈ wrapPairs c ↔ Wrap c x y := by
  classical
  simp only [wrapPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have hb : 1 ≤ x ∧ x ≤ 545 ∧ 1 ≤ y ∧ y ≤ 545 := by
      have hh := h
      simp only [Wrap] at hh
      omega
    exact ⟨⟨⟨hb.1,hb.2.1⟩,⟨hb.2.2.1,hb.2.2.2⟩⟩,h⟩

private theorem mem_selectedPairs {k : ℕ} {R : Finset ℕ} {p q : ℕ} :
    (p,q) ∈ selectedPairs k R ↔ Label k p ∧ Label k q ∧ p ≤ q ∧
      (p,q) ≠ (182,182) ∧ outputLabel p q ∈ R := by
  simp [selectedPairs, Label, and_assoc]

set_option maxRecDepth 32768 in
/-- The map from a label pair to its two high endpoints is a bijection. -/
theorem wrapPairs_card {c : ℕ → Fin 7} {k : ℕ} {R : Finset ℕ}
    (hk : k ≤ 36) (hp : Proper 545 c)
    (hs : ∀ p, 1 ≤ p → p ≤ 272 → (c p ≠ c (546-p) ↔ Label k p))
    (hhi : ∀ p, 1 ≤ p → p ≤ 272 → c p ≠ c (546-p) → c (546-p) = 6)
    (hlo : ∀ p, 1 ≤ p → p ≤ 272 → c p ≠ c (546-p) → c p ≠ 6)
    (hout : ∀ z, 219 ≤ z → z ≤ 327 →
      (c z = 6 ↔ min z (546-z) ∈ R))
    (h182 : c 182 ≠ 6) :
    (wrapPairs c).card = (selectedPairs k R).card := by
  classical
  symm
  apply Finset.card_bij (s := selectedPairs k R) (t := wrapPairs c) (fun t _ => (546-t.2,546-t.1))
  · rintro ⟨p,q⟩ ht
    obtain ⟨hpl,hql,hpq,hne,hR⟩ := (mem_selectedPairs (k := k) (R := R) (p := p) (q := q)).mp ht
    apply mem_wrapPairs.mpr
    exact (wrap_iff hk hp hs hhi hlo hout h182).mpr
      ⟨p,q,hpl,hql,hpq,hne,hR,rfl,rfl⟩
  · rintro ⟨p,q⟩ ht ⟨p',q'⟩ ht' he
    obtain ⟨hpl,hql,_,_,_⟩ := (mem_selectedPairs (k := k) (R := R) (p := p) (q := q)).mp ht
    obtain ⟨hpl',hql',_,_,_⟩ := (mem_selectedPairs (k := k) (R := R) (p := p') (q := q')).mp ht'
    have h1 := label_bounds hk hpl
    have h2 := label_bounds hk hql
    have h3 := label_bounds hk hpl'
    have h4 := label_bounds hk hql'
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨x,y⟩ ht
    have hw := (mem_wrapPairs (c := c) (x := x) (y := y)).mp ht
    obtain ⟨p,q,hpl,hql,hpq,hne,hR,hx,hy⟩ :=
      (wrap_iff hk hp hs hhi hlo hout h182).mp hw
    refine ⟨(p,q), (mem_selectedPairs (k := k) (R := R) (p := p) (q := q)).mpr ⟨hpl,hql,hpq,hne,hR⟩, ?_⟩
    exact Prod.ext hx.symm hy.symm

/-- The constructed seven-colour word. -/
def word (k : ℕ) (R : Finset ℕ) : ℕ → Fin 7 :=
  SevenSplitPaint.paint SevenSplitBase.base (SevenSplitPaint.sites k R)

set_option maxRecDepth 32768 in
/-- Its wrapped sums are counted by the selected fibres of the weight map. -/
theorem word_card (k : ℕ) (R : Finset ℕ) (hk : k ≤ 36) :
    (wrapPairs (word k R)).card = ∑ r ∈ R, SevenSplitWeights.weight k r := by
  have hp : Proper 545 (word k R) := by
    apply SevenSplitPaint.new_proper SevenSplitBase.base k R hk SevenSplitBase.base_proper
    intro x hx hx' h
    have h' := (SevenSplitBase.base_new x hx hx').mp h
    omega
  have hs : ∀ p, 1 ≤ p → p ≤ 272 →
      (word k R p ≠ word k R (546-p) ↔ Label k p) := by
    intro p h1 h2
    exact SevenSplitPaint.paint_split R hk ⟨h1,h2⟩ SevenSplitBase.base_split SevenSplitBase.base_new
  have hhi : ∀ p, 1 ≤ p → p ≤ 272 → word k R p ≠ word k R (546-p) → word k R (546-p) = 6 := by
    intro p h1 h2 h
    exact SevenSplitPaint.high_new R hk ⟨h1,h2⟩ SevenSplitBase.base_split SevenSplitBase.base_new h
  have hlo : ∀ p, 1 ≤ p → p ≤ 272 → word k R p ≠ word k R (546-p) → word k R p ≠ 6 := by
    intro p h1 h2 h
    exact SevenSplitPaint.low_old R hk ⟨h1,h2⟩ SevenSplitBase.base_split SevenSplitBase.base_new h
  have hout : ∀ z, 219 ≤ z → z ≤ 327 → (word k R z = 6 ↔ min z (546-z) ∈ R) := by
    intro z h1 h2
    exact SevenSplitPaint.middle_new R hk ⟨h1,h2⟩ SevenSplitBase.base_new
  have h182 : word k R 182 ≠ 6 := by
    have hm : 182 ∉ SevenSplitPaint.sites k R := by
      rw [SevenSplitPaint.sites_low hk (by omega) R]
      omega
    have hb : SevenSplitBase.base 182 ≠ 6 := by
      intro h
      have := (SevenSplitBase.base_new 182 (by omega) (by omega)).mp h
      omega
    simpa [word, SevenSplitPaint.paint, hm] using hb
  calc
    (wrapPairs (word k R)).card = (selectedPairs k R).card :=
      wrapPairs_card hk hp hs hhi hlo hout h182
    _ = ((SevenSplitWeights.pairs k).filter fun z => SevenSplitWeights.target z.1 z.2 ∈ R).card := by
      rfl
    _ = ∑ r ∈ R, SevenSplitWeights.weight k r := by
      symm
      exact Finset.sum_card_fiberwise_eq_card_filter _ _ _

end ClassicalSchur.SevenSplitCount
