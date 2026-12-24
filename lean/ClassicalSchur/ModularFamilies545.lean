/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClassicalSchur.ModularModel545Row01
import ClassicalSchur.ModularModel545Row02
import ClassicalSchur.ModularModel545Row03
import ClassicalSchur.ModularModel545Row04
import ClassicalSchur.ModularModel545Row05
import ClassicalSchur.ModularModel545Row06
import ClassicalSchur.ModularModel545Row07
import ClassicalSchur.ModularModel545Row08
import ClassicalSchur.ModularModel545Row09
import ClassicalSchur.ModularModel545Row10
import ClassicalSchur.ModularModel545Row11
import ClassicalSchur.ModularModel545Row12
import ClassicalSchur.ModularModel545Row13
import ClassicalSchur.ModularModel545Row14
import ClassicalSchur.ModularModel545Row15
import ClassicalSchur.ModularModel545Row16
import ClassicalSchur.ModularModel545Row17
import ClassicalSchur.ModularModel545Row18
import ClassicalSchur.ModularModel545Row19
import ClassicalSchur.ModularModel545Row20
import ClassicalSchur.ModularModel545Row21
import ClassicalSchur.ModularModel545Row22
import ClassicalSchur.ModularModel545Row23
import ClassicalSchur.ModularRoutes545
import ClassicalSchur.ModularSplitBound545
import ClassicalSchur.ModularPatternFive545Bridge

/-! Colour domains, projected constraints, and modular-sum formulas for all 23
locked patterns. Pattern indices are zero-based, sites run from 1 to 545,
and colours take values 0 through 5. -/

namespace ClassicalSchur.Locked545.ModularModel

structure Entry where
  masks : List Nat
  sums : List Row
  visible : List Nat
  bans : List Clause

def entries : List Entry := [
  ⟨Row1.narrow, Row1.keep, Row1.visible, Row1.bans⟩,
  ⟨Row2.narrow, Row2.keep, Row2.visible, Row2.bans⟩,
  ⟨Row3.narrow, Row3.keep, Row3.visible, Row3.bans⟩,
  ⟨Row4.narrow, Row4.keep, Row4.visible, Row4.bans⟩,
  ⟨Row5.narrow, Row5.keep, Row5.visible, Row5.bans⟩,
  ⟨Row6.narrow, Row6.keep, Row6.visible, Row6.bans⟩,
  ⟨Row7.narrow, Row7.keep, Row7.visible, Row7.bans⟩,
  ⟨Row8.narrow, Row8.keep, Row8.visible, Row8.bans⟩,
  ⟨Row9.narrow, Row9.keep, Row9.visible, Row9.bans⟩,
  ⟨Row10.narrow, Row10.keep, Row10.visible, Row10.bans⟩,
  ⟨Row11.narrow, Row11.keep, Row11.visible, Row11.bans⟩,
  ⟨Row12.narrow, Row12.keep, Row12.visible, Row12.bans⟩,
  ⟨Row13.narrow, Row13.keep, Row13.visible, Row13.bans⟩,
  ⟨Row14.narrow, Row14.keep, Row14.visible, Row14.bans⟩,
  ⟨Row15.narrow, Row15.keep, Row15.visible, Row15.bans⟩,
  ⟨Row16.narrow, Row16.keep, Row16.visible, Row16.bans⟩,
  ⟨Row17.narrow, Row17.keep, Row17.visible, Row17.bans⟩,
  ⟨Row18.narrow, Row18.keep, Row18.visible, Row18.bans⟩,
  ⟨Row19.narrow, Row19.keep, Row19.visible, Row19.bans⟩,
  ⟨Row20.narrow, Row20.keep, Row20.visible, Row20.bans⟩,
  ⟨Row21.narrow, Row21.keep, Row21.visible, Row21.bans⟩,
  ⟨Row22.narrow, Row22.keep, Row22.visible, Row22.bans⟩,
  ⟨Row23.narrow, Row23.keep, Row23.visible, Row23.bans⟩]

theorem entries_length : entries.length = 23 := rfl

def catalogue (k : Fin 23) : Entry := entries[k.val]'(by rw [entries_length]; exact k.isLt)

theorem catalogue_formula (k : Fin 23) {w : Nat → Fin 6}
    (hc : Completes cores[k.val]! w) (hp : SchurColoring 545 w) (x y : Nat) :
    ModularPair w x y ↔ ∃ c, (x,y,c) ∈ (catalogue k).sums ∧
      fires (fun i => (w i).val) (clause (catalogue k).masks (x,y,c)) := by
  fin_cases k
  · exact Row1.reduced_formula hc hp x y
  · exact Row2.reduced_formula hc hp x y
  · exact Row3.reduced_formula hc hp x y
  · exact Row4.reduced_formula hc hp x y
  · exact Row5.reduced_formula hc hp x y
  · exact Row6.reduced_formula hc hp x y
  · exact Row7.reduced_formula hc hp x y
  · exact Row8.reduced_formula hc hp x y
  · exact Row9.reduced_formula hc hp x y
  · exact Row10.reduced_formula hc hp x y
  · exact Row11.reduced_formula hc hp x y
  · exact Row12.reduced_formula hc hp x y
  · exact Row13.reduced_formula hc hp x y
  · exact Row14.reduced_formula hc hp x y
  · exact Row15.reduced_formula hc hp x y
  · exact Row16.reduced_formula hc hp x y
  · exact Row17.reduced_formula hc hp x y
  · exact Row18.reduced_formula hc hp x y
  · exact Row19.reduced_formula hc hp x y
  · exact Row20.reduced_formula hc hp x y
  · exact Row21.reduced_formula hc hp x y
  · exact Row22.reduced_formula hc hp x y
  · exact Row23.reduced_formula hc hp x y

theorem catalogue_projects (k : Fin 23) (a : Nat → Nat) :
    ((∀ i ∈ (catalogue k).visible, a i ∈ content (catalogue k).masks i) ∧
      avoids a (catalogue k).bans) ↔
    ∃ w : Nat → Fin 6, Completes cores[k.val]! w ∧ SchurColoring 545 w ∧
      ∀ i ∈ (catalogue k).visible, (w i).val = a i := by
  fin_cases k
  · exact Row1.extension a
  · exact Row2.extension a
  · exact Row3.extension a
  · exact Row4.extension a
  · exact Row5.extension a
  · exact Row6.extension a
  · exact Row7.extension a
  · exact Row8.extension a
  · exact Row9.extension a
  · exact Row10.extension a
  · exact Row11.extension a
  · exact Row12.extension a
  · exact Row13.extension a
  · exact Row14.extension a
  · exact Row15.extension a
  · exact Row16.extension a
  · exact Row17.extension a
  · exact Row18.extension a
  · exact Row19.extension a
  · exact Row20.extension a
  · exact Row21.extension a
  · exact Row22.extension a
  · exact Row23.extension a

def entryReadsVisible (e : Entry) : Bool :=
  e.sums.all (fun r => (clause e.masks r).all (fun t => e.visible.contains t.1))

theorem entry_size_data :
    entries.all (fun e => 28 ≤ e.visible.length && e.visible.length ≤ 55 &&
      e.bans.all (fun q => 2 ≤ q.length && q.length ≤ 3)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem all_reads_visible : entries.all entryReadsVisible = true := by
  decide +kernel

theorem catalogue_reads_visible (k : Fin 23) : entryReadsVisible (catalogue k) = true :=
  List.all_eq_true.mp all_reads_visible _ (List.getElem_mem (l := entries) _)

theorem modularPair_congr_on_visible (k : Fin 23) {w v : Nat → Fin 6}
    (hw : Completes cores[k.val]! w) (hv : Completes cores[k.val]! v)
    (hpw : SchurColoring 545 w) (hpv : SchurColoring 545 v)
    (he : ∀ i ∈ (catalogue k).visible, w i = v i) (x y : Nat) :
    ModularPair w x y ↔ ModularPair v x y := by
  rw [catalogue_formula k hw hpw, catalogue_formula k hv hpv]
  have reads (r : Row) (hr : r ∈ (catalogue k).sums) (p : Literal)
      (hp : p ∈ clause (catalogue k).masks r) : p.1 ∈ (catalogue k).visible := by
    have h := List.all_eq_true.mp (catalogue_reads_visible k) r hr
    simpa using List.all_eq_true.mp h p hp
  constructor
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, hc, fun p hp => (congrArg Fin.val (he _ (reads _ hc p hp)).symm).trans (hs p hp)⟩
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, hc, fun p hp => (congrArg Fin.val (he _ (reads _ hc p hp))).trans (hs p hp)⟩

end ClassicalSchur.Locked545.ModularModel
