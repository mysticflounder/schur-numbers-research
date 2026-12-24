/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClassicalSchur.UnitGapCheck545

/-! The two kinds of triples for a locked 545-site colouring. Each excluded
colour at an unpinned site has an ordinary Schur triple as a certificate. -/

namespace ClassicalSchur.Locked545.ModularModel
open ImageCheck

abbrev Literal := Nat × Nat
abbrev Clause := List Literal
abbrev Row := Nat × Nat × Nat

def result (r : Row) : Nat := (r.1 + r.2.1) % 546
def sites (r : Row) : List Nat := [r.1, r.2.1, result r]
def holds (w : Nat → Fin 6) (r : Row) : Prop :=
  ∀ i ∈ sites r, (w i).val = r.2.2

def has (m : List Nat) (i c : Nat) : Bool := (m[c]?.getD 0).testBit i
abbrev Hint := Nat × Nat × Nat

def hintOK (pin c : Nat) (h : Hint) : Bool :=
  let agrees := fun i => i == h.1 || pin.testBit (6*i + c)
  0 < h.2.1 && 0 < h.2.2 && h.2.1 + h.2.2 ≤ 545 &&
    agrees h.2.1 && agrees h.2.2 && agrees (h.2.1 + h.2.2)

def sites545 : List Nat := (List.range 545).map (·+1)

theorem mem_sites545 {i : Nat} (hi : 0 < i) (hl : i < 546) :
    i ∈ sites545 :=
  List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), by omega⟩

def domainOK (K : List Nat) (m : List Nat) (hs : List (List Hint)) : Bool :=
  let pin := pinMask K
  (List.range 6).all fun c =>
    let hints := hs[c]?.getD []
    let covered := hints.foldl (fun a h => a ||| (1 <<< h.1)) 0
    hints.all (hintOK pin c) &&
      sites545.all (fun i => has m i c ||
        (corePin pin i < 6 && corePin pin i != c) || covered.testBit i)

private theorem hit_hint {hs : List Hint} {acc i : Nat}
    (h : (hs.foldl (fun a h => a ||| (1 <<< h.1)) acc).testBit i = true) :
    acc.testBit i = true ∨ ∃ r ∈ hs, r.1 = i := by
  induction hs generalizing acc with
  | nil => exact Or.inl h
  | cons r rs ih =>
    rcases ih h with h' | ⟨s, hm, he⟩
    · simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq] at h'
      exact h'.elim Or.inl (fun he => Or.inr ⟨r, by simp, he⟩)
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hm, he⟩

theorem has_of_domainOK {K m : List Nat} {hs : List (List Hint)} {w : Nat → Fin 6}
    (h : domainOK K m hs = true) (hc : Completes K w) (hp : SchurColoring 545 w)
    {i : Nat} (hi : 0 < i) (hl : i < 546) :
    has m i (w i).val = true := by
  let c := (w i).val
  have hcolor := List.all_eq_true.mp h c (List.mem_range.mpr (w i).isLt)
  simp only [Bool.and_eq_true] at hcolor
  have hh := List.all_eq_true.mp hcolor.2 i (mem_sites545 hi hl)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hh
  rcases hh with (good | ⟨hpin, hne⟩) | hhit
  · exact good
  · exact (hne (corePin_eq (known_pinMask hc) hpin).symm).elim
  · obtain ⟨r, hr, hri⟩ := (hit_hint hhit).resolve_left (by simp)
    have hrule := List.all_eq_true.mp hcolor.1 r hr
    simp only [hintOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hrule
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hab⟩, h₁⟩, h₂⟩, h₃⟩ := hrule
    have holdsSite (j : Nat) (hj : j = r.1 ∨ (pinMask K).testBit (6*j+c) = true) :
        w j = w i := by
      rcases hj with he | he
      · rw [he, hri]
      · exact Fin.ext (known_pinMask hc j c (w i).isLt he)
    exact (hp _ _ ha hb hab ((holdsSite _ h₁).trans (holdsSite _ h₂).symm)
      ((holdsSite _ h₃).trans (holdsSite _ h₁).symm)).elim

def allRowsOK (m : List Nat) (rs : List Row) : Bool :=
  (List.range 6).all fun c =>
    let pairs := (rs.filter (fun r => r.2.2 == c)).map fun r => (r.1,r.2.1)
    checkModularSums (m[c]?.getD 0) fun a b => a == 0 || b == 0 ||
      b < a || pairs.contains (a,b)

theorem mem_of_holds {K m : List Nat} {hs : List (List Hint)} {rs : List Row}
    {w : Nat → Fin 6} (hd : domainOK K m hs = true) (hr : allRowsOK m rs = true)
    (hc : Completes K w) (hp : SchurColoring 545 w) {r : Row}
    (ha : 0 < r.1) (hab : r.1 ≤ r.2.1) (hb : r.2.1 < 546)
    (hz : 0 < result r) (hcr : r.2.2 < 6) (hh : holds w r) : r ∈ rs := by
  rcases r with ⟨a,b,c⟩
  dsimp only [Prod.fst, Prod.snd] at ha hab hb hcr
  have h := List.all_eq_true.mp hr c (List.mem_range.mpr hcr)
  have ha' := has_of_domainOK hd hc hp ha (by omega)
  have hb' := has_of_domainOK hd hc hp (show 0 < b by omega) hb
  have hz' := has_of_domainOK hd hc hp hz (show result (a,b,c) < 546 from Nat.mod_lt _ (by decide))
  have getA := hh a (by simp [sites])
  have getB := hh b (by simp [sites])
  have getZ := hh (result (a,b,c)) (by simp [sites])
  rw [getA] at ha'
  rw [getB] at hb'
  rw [getZ] at hz'
  have hrow := checkModularSums_sound h (show a < 546 by omega) hb ha' hb' hz'
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hrow
  rcases hrow with ((he | he) | he) | he
  · omega
  · omega
  · omega
  · obtain ⟨⟨x,y,d⟩, hm, hxy⟩ := List.mem_map.mp he
    obtain ⟨hmem, he⟩ := List.mem_filter.mp hm
    simp only [beq_iff_eq] at he
    simp only [Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl,rfl⟩
    subst d
    exact hmem

def ModularPair (w : Nat → Fin 6) (x y : Nat) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ 545 ∧ 546 < x+y ∧
    w x = w y ∧ w x = w (x+y-546)

def rowWindow (r : Row) : Bool :=
  0 < r.1 && r.1 ≤ r.2.1 && r.2.1 ≤ 545 && 0 < result r && r.2.2 < 6

theorem modularPair_iff {K m : List Nat} {hs : List (List Hint)} {rs : List Row}
    (hd : domainOK K m hs = true) (hr : allRowsOK m rs = true)
    (hc : rs.all rowWindow = true)
    {w : Nat → Fin 6} (hf : Completes K w) (hp : SchurColoring 545 w) (x y : Nat) :
    ModularPair w x y ↔ 546 < x+y ∧ ∃ c, (x,y,c) ∈ rs ∧ holds w (x,y,c) := by
  constructor
  · rintro ⟨hx, hxy, hy, hs', hsame, hres⟩
    let c := (w x).val
    have hr' : result (x,y,c) = x+y-546 := by
      simp only [result]
      omega
    have hh : holds w (x,y,c) := by
      intro i hi
      simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rfl
      · exact congrArg Fin.val hsame.symm
      · rw [hr', ← hres]
    exact ⟨hs',c,mem_of_holds hd hr hf hp hx hxy (Nat.lt_succ_of_le hy)
      (by rw [hr']; omega) (w x).isLt hh, hh⟩
  · rintro ⟨hw',c,hm,hh⟩
    have hw := List.all_eq_true.mp hc _ hm
    simp only [rowWindow, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hx,hxy⟩,hy⟩,hz⟩,hcol⟩ := hw
    have hr' : result (x,y,c) = x+y-546 := by
      simp only [result]
      omega
    have hA := hh x (by simp [sites])
    have hB := hh y (by simp [sites])
    have hC := hh (result (x,y,c)) (by simp [sites])
    refine ⟨hx,hxy,hy,hw',Fin.ext (hA.trans hB.symm),?_⟩
    rw [← hr']
    exact Fin.ext (hA.trans hC.symm)

end ClassicalSchur.Locked545.ModularModel
