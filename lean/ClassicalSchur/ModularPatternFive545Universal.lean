/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.ModularPatternFive545
import ClassicalSchur.ModularModel545

/-! Universal restriction for a proper pattern-five completion with exactly
four specified split representatives. -/

namespace ClassicalSchur.Locked545.ModularPatternFive
open ModularModel

/-- Both summands of a modular pair have different colours from their reflections. -/
private theorem pair_reflection_split {w : ℕ → Fin 6} (hp : SchurColoring 545 w)
    {x y : ℕ} (h : ModularPair w x y) :
    w x ≠ w (546 - x) ∧ w y ≠ w (546 - y) := by
  obtain ⟨hx,hxy,hy,hw,hc,hz⟩ := h
  have hxle : x ≤ 545 := by omega
  constructor
  · intro he
    apply hp (546 - x) (x + y - 546) (by omega) (by omega) (by omega)
    · exact he.symm.trans hz
    · rw [show 546 - x + (x + y - 546) = y by omega]
      exact hc.symm.trans he
  · intro he
    apply hp (546 - y) (x + y - 546) (by omega) (by omega) (by omega)
    · exact he.symm.trans (hc.symm.trans hz)
    · rw [show 546 - y + (x + y - 546) = x by omega]
      exact hc.trans he

private def Endpoint (x : ℕ) : Prop :=
  x = 18 ∨ x = 61 ∨ x = 182 ∨ x = 191 ∨
  x = 528 ∨ x = 485 ∨ x = 364 ∨ x = 355

private theorem endpoint_of_split {w : ℕ → Fin 6}
    (hs : ∀ i, 1 ≤ i → i ≤ 272 →
      (w i ≠ w (546-i) ↔ i = 18 ∨ i = 61 ∨ i = 182 ∨ i = 191))
    {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 545) (h : w x ≠ w (546-x)) : Endpoint x := by
  unfold Endpoint
  by_cases hsmall : x ≤ 272
  · have ht := (hs x hx hsmall).mp h
    omega
  · have hmid : x ≠ 273 := by
      intro he; subst x; exact h rfl
    have hpos : 1 ≤ 546-x := by omega
    have hbound : 546-x ≤ 272 := by omega
    have hrev : w (546-x) ≠ w (546-(546-x)) := by
      intro he
      have he' : 546 - (546-x) = x := by omega
      rw [he'] at he
      exact h he.symm
    have ht := (hs (546-x) hpos hbound).mp hrev
    omega

/-- The four-split condition restricts wrapped pairs to 16 possibilities. -/
private theorem pair_cases {w : ℕ → Fin 6} (hp : SchurColoring 545 w)
    (hs : ∀ i, 1 ≤ i → i ≤ 272 →
      (w i ≠ w (546-i) ↔ i = 18 ∨ i = 61 ∨ i = 182 ∨ i = 191))
    {x y : ℕ} (h : ModularPair w x y) :
    (x=61 ∧ y=528) ∨ (x=182 ∧ y=485) ∨ (x=182 ∧ y=528) ∨
    (x=191 ∧ y=364) ∨ (x=191 ∧ y=485) ∨ (x=191 ∧ y=528) ∨
    (x=355 ∧ y=355) ∨ (x=355 ∧ y=364) ∨ (x=355 ∧ y=485) ∨
    (x=355 ∧ y=528) ∨ (x=364 ∧ y=364) ∨ (x=364 ∧ y=485) ∨
    (x=364 ∧ y=528) ∨ (x=485 ∧ y=485) ∨ (x=485 ∧ y=528) ∨
    (x=528 ∧ y=528) := by
  obtain ⟨h₁,h₂⟩ := pair_reflection_split hp h
  have hx := endpoint_of_split hs (by rcases h with ⟨h,_,_,_,_,_⟩; omega)
    (by rcases h with ⟨_,hxy,hy,_,_,_⟩; omega) h₁
  have hy := endpoint_of_split hs (by rcases h with ⟨hx,hxy,_,_,_,_⟩; omega)
    (by rcases h with ⟨_,_,hy,_,_,_⟩; omega) h₂
  unfold Endpoint at hx hy
  obtain ⟨_,hxy,_,hw,_,_⟩ := h
  rcases hx with h | h | h | h | h | h | h | h <;>
    rcases hy with h' | h' | h' | h' | h' | h' | h' | h' <;> omega

/-- The five colour tests, with the TSV colour 2 represented by value 1. -/
def testColour (w : ℕ → Fin 6) (i : ℕ) : Bool := decide ((w i).val = 1)

private theorem colourFacts {w : ℕ → Fin 6} (hc : Completes cores[4]! w)
    (hp : SchurColoring 545 w) :
    ((w 43).val = 4) ∧
    ((w 182).val = 1) ∧
    ((w 191).val = 3) ∧
    ((w 355).val = 1) ∧
    ((w 364).val = 3) ∧
    ((w 164).val = 1) ∧
    ((w 337).val = 1) ∧
    ((w 424).val = 1) ∧
    ((w 130).val = 3) ∧
    ((w 510).val = 4) ∧
    ((w 528).val = 0 ∨ (w 528).val = 1 ∨ (w 528).val = 2 ∨ (w 528).val = 3) ∧
    ((w 485).val = 1 ∨ (w 485).val = 4 ∨ (w 485).val = 5) := by

  have h43 : (w 43).val = 4 := hc 43 4 (by decide) (by decide) (by decide +kernel) (by decide)

  have h182 : (w 182).val = 1 := hc 182 1 (by decide) (by decide) (by decide +kernel) (by decide)

  have h191 : (w 191).val = 3 := hc 191 3 (by decide) (by decide) (by decide +kernel) (by decide)

  have h355 : (w 355).val = 1 := hc 355 1 (by decide) (by decide) (by decide +kernel) (by decide)

  have h364 : (w 364).val = 3 := hc 364 3 (by decide) (by decide) (by decide +kernel) (by decide)

  have h164 : (w 164).val = 1 := hc 164 1 (by decide) (by decide) (by decide +kernel) (by decide)

  have h337 : (w 337).val = 1 := hc 337 1 (by decide) (by decide) (by decide +kernel) (by decide)

  have h424 : (w 424).val = 1 := hc 424 1 (by decide) (by decide) (by decide +kernel) (by decide)

  have h130 : (w 130).val = 3 := hc 130 3 (by decide) (by decide) (by decide +kernel) (by decide)

  have h510 : (w 510).val = 4 := hc 510 4 (by decide) (by decide) (by decide +kernel) (by decide)

  have h10 : (w 10).val = 4 := hc 10 4 (by decide) (by decide) (by decide +kernel) (by decide)

  have h518 : (w 518).val = 4 := hc 518 4 (by decide) (by decide) (by decide +kernel) (by decide)

  have h58 : (w 58).val = 5 := hc 58 5 (by decide) (by decide) (by decide +kernel) (by decide)

  have h470 : (w 470).val = 5 := hc 470 5 (by decide) (by decide) (by decide +kernel) (by decide)

  have h22 : (w 22).val = 0 := hc 22 0 (by decide) (by decide) (by decide +kernel) (by decide)

  have h507 : (w 507).val = 0 := hc 507 0 (by decide) (by decide) (by decide +kernel) (by decide)

  have h274 : (w 274).val = 2 := hc 274 2 (by decide) (by decide) (by decide +kernel) (by decide)

  have h211 : (w 211).val = 2 := hc 211 2 (by decide) (by decide) (by decide +kernel) (by decide)

  have h362 : (w 362).val = 3 := hc 362 3 (by decide) (by decide) (by decide +kernel) (by decide)

  have h123 : (w 123).val = 3 := hc 123 3 (by decide) (by decide) (by decide +kernel) (by decide)

  have h528ne4 : (w 528).val ≠ 4 := by
    intro he
    have bad := hp 10 518 (by decide) (by decide) (by decide) (Fin.ext (h10.trans h518.symm))
    apply bad
    exact Fin.ext (he.trans h10.symm)

  have h528ne5 : (w 528).val ≠ 5 := by
    intro he
    have bad := hp 58 470 (by decide) (by decide) (by decide) (Fin.ext (h58.trans h470.symm))
    apply bad
    exact Fin.ext (he.trans h58.symm)

  have h485ne2 : (w 485).val ≠ 2 := by
    intro he
    have bad := hp 274 211 (by decide) (by decide) (by decide) (Fin.ext (h274.trans h211.symm))
    apply bad
    exact Fin.ext (he.trans h274.symm)

  have h485ne3 : (w 485).val ≠ 3 := by
    intro he
    have bad := hp 362 123 (by decide) (by decide) (by decide) (Fin.ext (h362.trans h123.symm))
    apply bad
    exact Fin.ext (he.trans h362.symm)

  have h485ne0 : (w 485).val ≠ 0 := by
    intro he
    have bad := hp 22 485 (by decide) (by decide) (by decide) (Fin.ext (h22.trans he.symm))
    apply bad
    exact Fin.ext (h507.trans h22.symm)
  have h528lt := (w 528).isLt
  have h485lt := (w 485).isLt
  have h528 : (w 528).val = 0 ∨ (w 528).val = 1 ∨ (w 528).val = 2 ∨ (w 528).val = 3 := by omega
  have h485 : (w 485).val = 1 ∨ (w 485).val = 4 ∨ (w 485).val = 5 := by omega
  exact ⟨h43,h182,h191,h355,h364,h164,h337,h424,h130,h510,h528,h485⟩

/-- All candidate sums, before any of the five tests are evaluated. -/
def candidates : Finset (ℕ × ℕ) :=
  {(191,364), (355,355), (182,528), (355,528),
   (485,485), (182,485), (355,485), (485,528)}

private theorem signature_subset (a d u v t : Bool) :
    signature a d u v t ⊆ candidates := by
  cases a <;> cases d <;> cases u <;> cases v <;> cases t <;> decide +kernel

private theorem mem_if_empty {α : Type} [DecidableEq α] (x : α) (p : Prop)
    [Decidable p] (s : Finset α) :
    x ∈ (if p then s else ∅) ↔ p ∧ x ∈ s := by
  split_ifs <;> simp_all

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- For every proper pattern-five word with these four splits, the five
colour tests determine all modular pairs. -/
theorem universal_formula {w : ℕ → Fin 6} (hc : Completes cores[4]! w)
    (hp : SchurColoring 545 w)
    (hs : ∀ i, 1 ≤ i → i ≤ 272 →
      (w i ≠ w (546-i) ↔ i = 18 ∨ i = 61 ∨ i = 182 ∨ i = 191))
    (x y : ℕ) :
    ModularPair w x y ↔
      (x,y) ∈ signature (testColour w 528) (testColour w 485)
        (testColour w 121) (testColour w 294) (testColour w 467) := by
  obtain ⟨h43,h182,h191,h355,h364,h164,h337,h424,h130,h510,h528,h485⟩ :=
    colourFacts hc hp
  have h9 : (w 9).val = 3 := hc 9 3 (by decide) (by decide) (by decide +kernel) (by decide)
  have h173 : (w 173).val = 0 := hc 173 0 (by decide) (by decide) (by decide +kernel) (by decide)
  have h346 : (w 346).val = 5 := hc 346 5 (by decide) (by decide) (by decide +kernel) (by decide)
  constructor
  · intro hm
    have hr := pair_cases hp hs hm
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp [ModularPair, signature, testColour, Fin.ext_iff, mem_if_empty,
      h9,h173,h346,h43,h182,h191,h355,h364,h164,h337,h424,h130,h510] at hm ⊢
    all_goals simp_all
    all_goals omega
  · intro hm
    have hr := signature_subset _ _ _ _ _ hm
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp [ModularPair, signature, testColour, Fin.ext_iff, mem_if_empty,
      h9,h182,h191,h355,h364,h164,h337,h424] at hm ⊢
    all_goals simp_all

/-- Modular pairs as a finite set, on the canonical range 1 through 545. -/
noncomputable def pairSet (w : ℕ → Fin 6) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 1 545) ×ˢ (Finset.Icc 1 545)).filter
    fun p => ModularPair w p.1 p.2

theorem mem_pairSet {w : ℕ → Fin 6} {x y : ℕ} :
    (x,y) ∈ pairSet w ↔ ModularPair w x y := by
  simp only [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have hb : 1 ≤ x ∧ x ≤ 545 ∧ 1 ≤ y ∧ y ≤ 545 := by
      have hh := h
      simp only [ModularPair] at hh
      omega
    exact ⟨⟨⟨hb.1,hb.2.1⟩,⟨hb.2.2.1,hb.2.2.2⟩⟩,h⟩

/-- The universal classification, expressed as equality of finite sets. -/
theorem pairSet_eq_signature {w : ℕ → Fin 6} (hc : Completes cores[4]! w)
    (hp : SchurColoring 545 w)
    (hs : ∀ i, 1 ≤ i → i ≤ 272 →
      (w i ≠ w (546-i) ↔ i = 18 ∨ i = 61 ∨ i = 182 ∨ i = 191)) :
    pairSet w = signature (testColour w 528) (testColour w 485)
      (testColour w 121) (testColour w 294) (testColour w 467) := by
  ext ⟨x,y⟩
  rw [mem_pairSet, universal_formula hc hp hs]

/-- The complete finite pool of possible signatures. -/
def signaturePool : Finset (Finset (ℕ × ℕ)) :=
  (choices.map fun (a,d,u,v,t) => signature a d u v t).toFinset

theorem signaturePool_card : signaturePool.card = 14 := by decide +kernel

theorem signature_mem_pool (a d u v t : Bool) :
    signature a d u v t ∈ signaturePool := by
  cases a <;> cases d <;> cases u <;> cases v <;> cases t <;> decide +kernel

/-- Every proper completion with the four splits lies in the 14-set pool. -/
theorem pairSet_mem_pool {w : ℕ → Fin 6} (hc : Completes cores[4]! w)
    (hp : SchurColoring 545 w)
    (hs : ∀ i, 1 ≤ i → i ≤ 272 →
      (w i ≠ w (546-i) ↔ i = 18 ∨ i = 61 ∨ i = 182 ∨ i = 191)) :
    pairSet w ∈ signaturePool := by
  rw [pairSet_eq_signature hc hp hs]
  exact signature_mem_pool _ _ _ _ _

private theorem word_tests (a d u v t : Bool) :
    testColour (word a d u v t) 528 = a ∧
    testColour (word a d u v t) 485 = d ∧
    testColour (word a d u v t) 121 = u ∧
    testColour (word a d u v t) 294 = v ∧
    testColour (word a d u v t) 467 = t := by
  cases a <;> cases d <;> cases u <;> cases v <;> cases t <;> decide +kernel

/-- Each member of the pool is realized by a checked proper completion. -/
theorem signaturePool_attained {P : Finset (ℕ × ℕ)} (hP : P ∈ signaturePool) :
    ∃ w : ℕ → Fin 6, Completes cores[4]! w ∧ SchurColoring 545 w ∧
      (∀ i, 1 ≤ i → i ≤ 272 →
        (w i ≠ w (546-i) ↔ i = 18 ∨ i = 61 ∨ i = 182 ∨ i = 191)) ∧
      pairSet w = P := by
  have hin : P ∈ choices.map (fun (a,d,u,v,t) => signature a d u v t) :=
    List.mem_toFinset.mp hP
  obtain ⟨⟨a,d,u,v,t⟩, _, he⟩ := List.mem_map.mp hin
  have hw := every_choice_witness a d u v t
  have hs : ∀ i, 1 ≤ i → i ≤ 272 →
      (word a d u v t i ≠ word a d u v t (546-i) ↔
        i = 18 ∨ i = 61 ∨ i = 182 ∨ i = 191) :=
    fun _ hi hi' => checkSplits_sound hw.2.2 hi hi'
  refine ⟨word a d u v t, hw.1, hw.2.1, hs, ?_⟩
  rw [pairSet_eq_signature hw.1 hw.2.1 hs]
  obtain ⟨ha,hd,hu,hv,ht⟩ := word_tests a d u v t
  simpa only [ha,hd,hu,hv,ht] using he
end ClassicalSchur.Locked545.ModularPatternFive
