/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalActualDeficitCoverage546
import ClassicalSchur.TerminalGeometricProfiles546

/-! Finite profile counts for the overlap bound. -/
namespace ClassicalSchur.TerminalOverlapProfileCensus546
open Finset ClassicalSchur.TerminalInsert546
open ClassicalSchur.TerminalActualDeficitCoverage546
open ClassicalSchur.TerminalGeometricProfiles546

def lowCount (k h : ℕ) : ℕ := k - 1 - h

def capacity (k h l : ℕ) : ℕ :=
  let m := lowCount k h
  m + h * (m + l) + Nat.choose (m + 1) 2

def target (h l : ℕ) : ℕ := 272 - h + Nat.choose (l + 1) 2

def pressure (k h l : ℕ) : ℕ :=
  let m := lowCount k h
  min l (m-l) * min h (max l (m-l))

def excluded (k h l : ℕ) : Prop := capacity k h l - target h l < pressure k h l

instance (k h l : ℕ) : Decidable (excluded k h l) := by
  unfold excluded
  infer_instance

/-- Any profile failing the min-bound is impossible for a maximal sum-free set. -/
theorem excluded_for_maximal (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B)) :
    ¬ excluded B.card (B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card
      ((B.filter (· ≤ 272)).filter (· ≤ 135)).card := by
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  let L := C.filter (· ≤ 135)
  have hp := set_card_partition B hB ht hs
  change B.card = 1 + C.card + H.card at hp
  have hm : C.card = B.card - 1 - H.card := by omega
  have hLC : L ⊆ C := filter_subset _ _
  have hr : (C \ L).card = C.card - L.card := card_sdiff_of_subset hLC
  have hb := set_overlap_bound B hB ht hs hmax
  change min L.card (C \ L).card * min H.card (max L.card (C \ L).card) ≤
    (C.card + H.card * (C.card + L.card) + Nat.choose (C.card + 1) 2) -
      ((272 - H.card) + Nat.choose (L.card + 1) 2) at hb
  change ¬ excluded B.card H.card L.card
  intro he
  simp only [excluded, pressure, capacity, lowCount, target, ← hm, ← hr] at he
  omega

/-- Profiles in the published comparison: h in [1,hmax], 0≤l≤m,
    and the original high/low coverage inequality. -/
def baseline (k hmax : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 hmax) ×ˢ (Icc 0 (k-1))).filter fun p =>
    p.2 ≤ lowCount k p.1 ∧ target p.1 p.2 ≤ capacity k p.1 p.2

def rejected (k hmax : ℕ) : Finset (ℕ × ℕ) :=
  (baseline k hmax).filter fun p => excluded k p.1 p.2

/-- Every listed rejected profile is impossible for a maximal terminal set. -/
theorem not_rejected_for_maximal (B : Finset ℕ)
    (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmaximal : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hmax : ℕ) :
    ((B.filter (fun x => 274 ≤ x ∧ x ≤ 545)).card,
      ((B.filter (· ≤ 272)).filter (· ≤ 135)).card) ∉ rejected B.card hmax := by
  intro hp
  exact excluded_for_maximal B hB ht hs hmaximal (mem_filter.mp hp).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem baseline25_count : (baseline 25 13).card = 175 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem rejected25_count : (rejected 25 13).card = 73 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem baseline26_count : (baseline 26 16).card = 224 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem rejected26_count : (rejected 26 16).card = 25 := by decide

end ClassicalSchur.TerminalOverlapProfileCensus546
