/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SplitRecord545
import ClassicalSchur.SplitFamilyDomains545

/-!
# A split record determines the locked family

The double on the first leg of a route forces its two endpoints to split.
Compare their colours with the colours at 182 and 364, which also split.
The four equalities are invariant under colour permutations.
For any two distinct families, the possible answers at the route labels
of one family are disjoint from the answers allowed by the other.
-/

namespace ClassicalSchur.Locked545.SplitFamily

open ModularModel ModularRoutes SplitRecord545

private def choices (m : List Nat) (p : Nat) : List (Nat × Nat) :=
  (content m p).flatMap fun a =>
    ((content m (546 - p)).filter fun b => a != b).map fun b => (a, b)

private def endpoints (w : Nat → Fin 6) (p : Nat) : Nat × Nat :=
  ((w p).val, (w (546 - p)).val)

private theorem mem_choices {m : List Nat} {w : Nat → Fin 6} {p : Nat}
    (hd : domainAssignment m w) (hs : w p ≠ w (546 - p)) :
    endpoints w p ∈ choices m p := by
  exact List.mem_flatMap.mpr ⟨_, hd p, List.mem_map.mpr
    ⟨_, List.mem_filter.mpr ⟨hd _, bne_iff_ne.mpr (fun he => hs (Fin.ext he))⟩, rfl⟩⟩

private def comparePairs (a b : Nat × Nat) : Bool × Bool × Bool × Bool :=
  (a.1 == b.1, a.1 == b.2, a.2 == b.1, a.2 == b.2)

private def signatures (m : List Nat) (p : Nat) : List (Bool × Bool × Bool × Bool) :=
  (choices m p).flatMap fun pair => (choices m 182).map (comparePairs pair)

private theorem mem_signatures {m : List Nat} {w : Nat → Fin 6} {p : Nat}
    (hd : domainAssignment m w) (hp : SchurColoring 545 w) (hs : w p ≠ w (546 - p)) :
    comparePairs (endpoints w p) (endpoints w 182) ∈ signatures m p := by
  have h182 : w 182 ≠ w (546 - 182) :=
    fun h => hp 182 182 (by decide) (by decide) (by decide) rfl h.symm
  exact List.mem_flatMap.mpr ⟨_, mem_choices hd hs, List.mem_map.mpr
    ⟨_, mem_choices hd h182, rfl⟩⟩

private theorem same_signature {w v : Nat → Fin 6} {π : Equiv.Perm (Fin 6)}
    (h : SameRecord w v π) (hw : SchurColoring 545 w)
    {p : Nat} (hl : 1 ≤ p) (hu : p ≤ 545) (hs : w p ≠ w (546 - p)) :
    comparePairs (endpoints w p) (endpoints w 182) =
      comparePairs (endpoints v p) (endpoints v 182) := by
  have transfer (x : Nat) (hx : 1 ≤ x) (hx' : x ≤ 545) (hne : w x ≠ w (546 - x)) :
      v x = π (w x) ∧ v (546 - x) = π (w (546 - x)) := by
    refine ⟨(h x hx hx').2 hne, (h (546 - x) (by omega) (by omega)).2 ?_⟩
    rw [show 546 - (546 - x) = x by omega]
    exact hne.symm
  obtain ⟨h₁, h₂⟩ := transfer p hl hu hs
  obtain ⟨h₃, h₄⟩ := transfer 182 (by decide) (by decide)
    (fun he => hw 182 182 (by decide) (by decide) (by decide) rfl he.symm)
  have injective (x y : Fin 6) : ((π x).val == (π y).val) = (x.val == y.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Fin.val_inj, Equiv.apply_eq_iff_eq]
  unfold endpoints
  rw [h₁, h₂, h₃, h₄]
  simp only [comparePairs, injective]

private def separated (k l : Fin 23) : Bool :=
  routeTable[k.val]!.all fun r =>
    (signatures (catalogue k).masks r.1).all fun s =>
      !(signatures (catalogue l).masks r.1).contains s

private theorem separated_checked :
    ∀ k l : Fin 23, k ≠ l → (separated k l || separated l k) = true := by
  decide +kernel

private theorem not_separated {k l : Fin 23} {w v : Nat → Fin 6} {π : Equiv.Perm (Fin 6)}
    (hw : Completes cores[k.val]! w) (hp : SchurColoring 545 w)
    (hv : Completes cores[l.val]! v) (hq : SchurColoring 545 v) (h : SameRecord w v π) :
    separated k l ≠ true := by
  have hk : k.val < cores.length := by
    rw [show cores.length = 23 by decide +kernel]
    exact k.isLt
  obtain ⟨r, hr, hocc, _⟩ := classify hp hk hw
  have hb := legs_wrap r hocc.1 (546 - r.1, 546 - r.1) (by simp [legs])
  dsimp only at hb
  have hs := hocc.split hp
  have ht := (h r.1 (by omega) (by omega)).1.mp hs
  have hfirst := mem_signatures (catalogue_domains k hw hp) hp hs
  have hsecond := mem_signatures (catalogue_domains l hv hq) hq ht
  rw [same_signature h hp (by omega) (by omega) hs] at hfirst
  intro he
  have hn := List.all_eq_true.mp (List.all_eq_true.mp he r hr) _ hfirst
  simp [hsecond] at hn

/-- Colour renaming may act on the whole split record. The family indices
of two proper completions with that record must agree. -/
theorem same_family {k l : Fin 23} {w v : Nat → Fin 6} {π : Equiv.Perm (Fin 6)}
    (hw : Completes cores[k.val]! w) (hp : SchurColoring 545 w)
    (hv : Completes cores[l.val]! v) (hq : SchurColoring 545 v) (h : SameRecord w v π) :
    k = l := by
  by_contra hne
  rcases Bool.or_eq_true_iff.mp (separated_checked k l hne) with hkl | hlk
  · exact not_separated hw hp hv hq h hkl
  · exact not_separated hv hq hw hp h.symm hlk

end ClassicalSchur.Locked545.SplitFamily
