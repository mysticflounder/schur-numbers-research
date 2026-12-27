/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SplitLossCheck

namespace ClassicalSchur.SplitLoss
open Locked545.ModularModel SplitRecord545 ModularSplitBound545
attribute [local irreducible] modularPairs splitLabels

abbrev Bins := List (List Event)

/-- Every possible loss belongs to a bin. Within a bin, two candidates for
distinct summand pairs must fail at least one necessary test. -/
def checked (m : List Nat) (rs : List Row) (bs : Bins) : Bool :=
  bs.length ≤ 6 &&
  (rs.all fun r => (candidates m r).all fun t =>
    (bs.any fun b => decide (t ∈ b)) || !possible m [t]) &&
  (bs.all fun b => b.all fun t => b.all fun u =>
    (t.x == u.x && t.y == u.y) || !possible m [t,u])

theorem loss_bound {w v : Nat → Fin 6} {π : Equiv.Perm (Fin 6)}
    {m : List Nat} {rs : List Row} {bs : Bins}
    (hw : domainAssignment m w) (hv : domainAssignment m v)
    (hp : SchurColoring 545 w) (hq : SchurColoring 545 v) (h : SameRecord w v π)
    (rows : ∀ x y, (x,y) ∈ modularPairs w → ∃ c, (x,y,c) ∈ rs ∧ holds w (x,y,c))
    (hc : checked m rs bs = true) : (modularPairs w \ modularPairs v).card ≤ 6 := by
  classical
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hlen,hcover⟩,hbins⟩ := hc
  let S := modularPairs w \ modularPairs v
  have locate (p : ↥S) :
      ∃ b ∈ bs, ∃ t ∈ b, Realized w v π t ∧ (t.x,t.y) = p.val := by
    obtain ⟨⟨x,y⟩,hm⟩ := p
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨c,hr,ho⟩ := rows x y ha
    obtain ⟨t,ht,he,eq⟩ := find_event hp h hw hv ha hb ho
    have ok : possible m [t] = true :=
      possible_of_realized hw hv hp hq h (by simpa using he)
    have cov := List.all_eq_true.mp (List.all_eq_true.mp hcover _ hr) t ht
    simp only [ok, Bool.not_true, Bool.or_false, List.any_eq_true, decide_eq_true_eq] at cov
    obtain ⟨b,hb',ht'⟩ := cov
    exact ⟨b,hb',t,ht',he,eq⟩
  choose f hf using locate
  let g : ↥S → ↥bs.toFinset := fun p => ⟨f p,List.mem_toFinset.mpr (hf p).1⟩
  have inj : Function.Injective g := by
    intro p q he
    have ef : f p = f q := congrArg Subtype.val he
    obtain ⟨t,ht,htr,et⟩ := (hf p).2
    obtain ⟨u,hu,hur,eu⟩ := (hf q).2
    rw [← ef] at hu
    have hb := List.all_eq_true.mp hbins _ (hf p).1
    have hpq := List.all_eq_true.mp (List.all_eq_true.mp hb t ht) u hu
    have ok : possible m [t,u] = true := by
      apply possible_of_realized hw hv hp hq h
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact htr
      · exact hur
    simp only [ok,Bool.not_true,Bool.or_false,Bool.and_eq_true,beq_iff_eq] at hpq
    exact Subtype.ext (et.symm.trans ((Prod.ext hpq.1 hpq.2).trans eu))
  exact (Finset.card_le_card_of_injective inj).trans
    ((List.toFinset_card_le _).trans hlen)

end ClassicalSchur.SplitLoss
