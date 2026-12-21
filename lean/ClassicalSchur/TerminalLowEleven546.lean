/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalActualDeficitCoverage546
import ClassicalSchur.TerminalGeometricProfiles546

namespace ClassicalSchur.TerminalLowEleven546
open Finset ClassicalSchur.TerminalInsert546
open ClassicalSchur.TerminalActualDeficitCoverage546
open ClassicalSchur.TerminalGeometricProfiles546
open ClassicalSchur.TerminalGeometricSaturated546

def capacity (h l : ℕ) : ℕ :=
  let m := 24 - h
  m + h * (m + l) + Nat.choose (m + 1) 2

def target (h l : ℕ) : ℕ := 272 - h + Nat.choose (l + 1) 2

def pressure (h l : ℕ) : ℕ :=
  let m := 24 - h
  min l (m-l) * min h (max l (m-l))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem numeric_exclusion : ∀ h ∈ Icc 0 5, ∀ l ∈ Icc 12 24,
    ¬ (target h l ≤ capacity h l ∧
      pressure h l ≤ capacity h l - target h l) := by decide

/-- A maximal sum-free terminal set of size 25 with at most five high sites
    has at most eleven sites in [1,135]. No coloring hypothesis is used. -/
theorem low_le_eleven (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hcard : B.card = 25)
    (hhi : (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card ≤ 5) :
    ((B.filter (· ≤ 272)).filter (· ≤ 135)).card ≤ 11 := by
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  let L := C.filter (· ≤ 135)
  have hp := set_card_partition B hB ht hs
  change B.card = 1 + C.card + H.card at hp
  have hm : C.card = 24 - H.card := by omega
  have hLC : L ⊆ C := filter_subset _ _
  have hlm : L.card ≤ C.card := card_le_card hLC
  have hl24 : L.card ≤ 24 := by omega
  have hr : (C \ L).card = C.card - L.card := card_sdiff_of_subset hLC
  have hc := set_bound B hB ht hs hmax
  change (272 - H.card) + _ + _ + _ + Nat.choose (L.card+1) 2 ≤
    C.card + H.card * (C.card + L.card) + Nat.choose (C.card+1) 2 at hc
  have htarget : target H.card L.card ≤ capacity H.card L.card := by
    dsimp [target, capacity]
    rw [← hm]
    omega
  have hb := set_overlap_bound B hB ht hs hmax
  change min L.card (C \ L).card * min H.card (max L.card (C \ L).card) ≤
    (C.card + H.card * (C.card + L.card) + Nat.choose (C.card + 1) 2) -
      ((272 - H.card) + Nat.choose (L.card + 1) 2) at hb
  have hpressure : pressure H.card L.card ≤ capacity H.card L.card - target H.card L.card := by
    simpa [pressure, capacity, target, ← hm, ← hr] using hb
  change L.card ≤ 11
  by_contra hn
  have he := numeric_exclusion H.card (mem_Icc.mpr ⟨Nat.zero_le _, hhi⟩)
    L.card (mem_Icc.mpr ⟨by omega, hl24⟩)
  exact he ⟨htarget, hpressure⟩

end ClassicalSchur.TerminalLowEleven546
