/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SplitLossEvent
import ClassicalSchur.SplitLossOrdinary

/-! A partition certificate for the directed difference of two sets of wraps.
Each bin permits at most one distinct lost pair. -/

namespace ClassicalSchur.SplitLoss
open Locked545.ModularModel SplitRecord545 ModularSplitBound545
attribute [local irreducible] modularPairs splitLabels

def fits (ts : List Event) (a b : Nat) : Bool :=
  ts.all fun t => (a == t.c) == (b == t.d)

def atSite (m : List Nat) (i : Nat) (f : Nat → Nat → Bool) : Bool :=
  (content m i).any fun a => (content m i).any fun b => f a b

def possible (m : List Nat) (ts : List Event) : Bool :=
  ts.all (fun t => fits ts t.c t.d) &&
  atSite m 182 (fits ts) &&
  atSite m 364 (fun h g => fits ts h g &&
    ts.all fun t => [t.x,t.y].all fun i =>
      atSite m (546-i) fun a b =>
        a != t.c && b != t.d && (a == h) == (b == g) && fits ts a b) &&
  consistent m (ts.flatMap Event.before) &&
  consistent m (ts.flatMap Event.after)

variable {w v : Nat → Fin 6} {π : Equiv.Perm (Fin 6)} {m : List Nat} {ts : List Event}

private theorem Rel.compare {a b c d : Nat} (ha : Rel π a b) (hc : Rel π c d) :
    ((a == c) == (b == d)) = true := by
  obtain ⟨i,rfl,rfl⟩ := ha
  obtain ⟨j,rfl,rfl⟩ := hc
  by_cases hij : i = j
  · simp [hij]
  · have h₁ : i.val ≠ j.val := fun he => hij (Fin.ext he)
    have h₂ : (π i).val ≠ (π j).val := fun he => hij (π.injective (Fin.ext he))
    simp [h₁,h₂]

private theorem site {i : Nat} {f : Nat → Nat → Bool}
    (hw : domainAssignment m w) (hv : domainAssignment m v)
    (h : f (w i).val (v i).val = true) : atSite m i f = true :=
  List.any_eq_true.mpr ⟨_, hw i, List.any_eq_true.mpr ⟨_, hv i, h⟩⟩

private theorem combine {f : Event → Clause} {a : Nat → Nat}
    (hs : ∀ t ∈ ts, fires a (f t)) : fires a (ts.flatMap f) := by
  intro p hp
  obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hp
  exact hs t ht p hm

theorem possible_of_realized (hw : domainAssignment m w) (hv : domainAssignment m v)
    (hp : SchurColoring 545 w) (hq : SchurColoring 545 v) (h : SameRecord w v π)
    (hs : ∀ t ∈ ts, Realized w v π t) : possible m ts = true := by
  have fit {a b : Nat} (he : Rel π a b) : fits ts a b = true :=
    List.all_eq_true.mpr fun t ht => he.compare (hs t ht).perm
  have sp : w 182 ≠ w 364 := (mem_splitLabels.mp (split_182 (proper_of_schurColoring hp))).2.2
  have lo : Rel π (w 182).val (v 182).val :=
    ⟨_, rfl, congrArg Fin.val ((h 182 (by decide) (by decide)).2 sp).symm⟩
  have hi : Rel π (w 364).val (v 364).val :=
    ⟨_, rfl, congrArg Fin.val ((h 364 (by decide) (by decide)).2 (Ne.symm sp)).symm⟩
  unfold possible
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨List.all_eq_true.mpr fun t ht => fit (hs t ht).perm, site hw hv (fit lo)⟩,
    site hw hv ?_⟩, consistent_of_fires hw hp (combine fun t ht => (hs t ht).hw)⟩,
    consistent_of_fires hv hq (combine fun t ht => (hs t ht).hv)⟩
  rw [Bool.and_eq_true]
  refine ⟨fit hi, List.all_eq_true.mpr fun t ht =>
    List.all_eq_true.mpr fun i hi' => site hw hv ?_⟩
  obtain ⟨sw,sv,hp'⟩ := (hs t ht).split i hi'
  have rel : Rel π (w (546-i)).val (v (546-i)).val :=
    ⟨_, rfl, congrArg Fin.val hp'.symm⟩
  have wc : (w i).val = t.c := (hs t ht).hw (i,t.c) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl <;> simp [Event.before])
  have vd : (v i).val = t.d := (hs t ht).hv (i,t.d) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl <;> simp [Event.after])
  have nc : (w (546-i)).val ≠ t.c := fun e => sw (Fin.ext (wc.trans e.symm))
  have nd : (v (546-i)).val ≠ t.d := fun e => sv (Fin.ext (vd.trans e.symm))
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨bne_iff_ne.mpr nc,bne_iff_ne.mpr nd⟩,rel.compare hi⟩,fit rel⟩
