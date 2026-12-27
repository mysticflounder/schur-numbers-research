/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SplitRecord545
import ClassicalSchur.ModularModel545Search

/-! A lost wrap fixes four sites in each word. Both summands split and
the output must match its reflection in each word. -/

namespace ClassicalSchur.SplitLoss
open Locked545.ModularModel SplitRecord545 ModularSplitBound545
attribute [local irreducible] modularPairs splitLabels

structure Event where
  x : Nat
  y : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq

def Event.z (t : Event) := t.x + t.y - 546
def Event.before (t : Event) : Clause :=
  [(t.x,t.c), (t.y,t.c), (t.z,t.c), (546-t.z,t.c)]
def Event.after (t : Event) : Clause :=
  [(t.x,t.d), (t.y,t.d), (t.z,t.e), (546-t.z,t.e)]

def Rel (π : Equiv.Perm (Fin 6)) (a b : Nat) : Prop :=
  ∃ i : Fin 6, i.val = a ∧ (π i).val = b

structure Realized (w v : Nat → Fin 6) (π : Equiv.Perm (Fin 6)) (t : Event) : Prop where
  hw : fires (fun i => (w i).val) t.before
  hv : fires (fun i => (v i).val) t.after
  perm : Rel π t.c t.d
  split : ∀ i ∈ [t.x, t.y], w i ≠ w (546-i) ∧ v i ≠ v (546-i) ∧
    v (546-i) = π (w (546-i))

def candidates (m : List Nat) (r : Row) : List Event :=
  let (x,y,c) := r
  let z := x+y-546
  if c ∈ content m (546-z) then
    (content m x).flatMap fun d =>
      if d ∈ content m y then
        ((content m z).filter fun e => d != e && e ∈ content m (546-z)).map
          fun e => ⟨x,y,c,d,e⟩
      else []
  else []

private theorem summand {w : Nat → Fin 6} (hp : SchurColoring 545 w) {x y : Nat}
    (hx : x ≤ 545) (hy : y ≤ 545) (hs : 546 < x+y)
    (h : w x = w y) (hz : w x = w (x+y-546)) : w x ≠ w (546-x) := by
  intro he
  apply hp (546-x) (x+y-546) (by omega) (by omega) (by omega) (he.symm.trans hz)
  rw [show 546-x+(x+y-546) = y by omega]
  exact h.symm.trans he

private theorem four {a : Nat → Nat} {i j k l b c : Nat}
    (hi : a i = b) (hj : a j = b) (hk : a k = c) (hl : a l = c) :
    fires a [(i,b),(j,b),(k,c),(l,c)] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hi
  · exact hj
  · exact hk
  · exact hl

theorem find_event {m : List Nat} {w v : Nat → Fin 6} {π : Equiv.Perm (Fin 6)}
    (hp : SchurColoring 545 w) (h : SameRecord w v π)
    (hw : domainAssignment m w) (hv : domainAssignment m v)
    {x y : Nat} (ha : (x,y) ∈ modularPairs w) (hb : (x,y) ∉ modularPairs v)
    {c : Nat} (hc : holds w (x,y,c)) :
    ∃ t ∈ candidates m (x,y,c), Realized w v π t ∧ (t.x,t.y) = (x,y) := by
  obtain ⟨hx,hxy,hy,hs,he,hz⟩ := modularPairs_spec.mp ha
  have sx := summand hp (hxy.trans hy) hy hs he hz
  have sy := summand hp hy (hxy.trans hy) (by omega) he.symm
    (by rw [Nat.add_comm y x]; exact he.symm.trans hz)
  have splitAt (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 545) (si : w i ≠ w (546-i)) :
      w i ≠ w (546-i) ∧ v i ≠ v (546-i) ∧ v (546-i) = π (w (546-i)) := by
    refine ⟨si, (h i lo hi).1.mp si, (h (546-i) (by omega) (by omega)).2 ?_⟩
    rw [show 546-(546-i) = i by omega]
    exact Ne.symm si
  have ex := (h x hx (by omega)).2 sx
  have ey := (h y (by omega) hy).2 sy
  have ev : v x = v y := by rw [ex,ey,he]
  let z := x+y-546
  have ne : v x ≠ v z := fun eq => hb (modularPairs_spec.mpr ⟨hx,hxy,hy,hs,ev,eq⟩)
  have hrec := h z (by unfold z; omega) (by unfold z; omega)
  have ew : w z = w (546-z) := by
    by_contra hn
    exact ne (ex.trans ((congrArg π hz).trans (hrec.2 hn).symm))
  have ez : v z = v (546-z) := by
    by_contra hn
    exact hrec.1.mpr hn ew
  have hcx : (w x).val = c := hc x (by simp [sites])
  have hcw : (w z).val = c := (congrArg Fin.val hz.symm).trans hcx
  have hcm : c ∈ content m (546-z) := by rw [← hcw,ew]; exact hw _
  refine ⟨⟨x,y,c,(v x).val,(v z).val⟩, ?_, ?_, rfl⟩
  · have dy : (v x).val ∈ content m y := by rw [ev]; exact hv _
    have em : (v z).val ∈ content m (546-z) := by rw [ez]; exact hv _
    unfold z at hcm em ⊢
    simp only [candidates, hcm, ↓reduceIte, List.mem_flatMap]
    refine ⟨(v x).val, hv _, ?_⟩
    simp only [dy, ↓reduceIte]
    exact List.mem_map.mpr ⟨(v z).val, List.mem_filter.mpr ⟨hv _, by
      rw [Bool.and_eq_true]
      exact ⟨bne_iff_ne.mpr (fun heq => ne (Fin.ext heq)), decide_eq_true em⟩⟩, rfl⟩
  · refine ⟨?_, ?_, ⟨w x,hcx,congrArg Fin.val ex.symm⟩, ?_⟩
    · exact four (a := fun i => (w i).val) hcx ((congrArg Fin.val he.symm).trans hcx)
        hcw ((congrArg Fin.val ew.symm).trans hcw)
    · exact four (a := fun i => (v i).val) (i := x) (k := z) rfl
        (congrArg Fin.val ev.symm) rfl (congrArg Fin.val ez.symm)
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact splitAt _ hx (by omega) sx
      · exact splitAt _ (by omega) hy sy

end ClassicalSchur.SplitLoss
