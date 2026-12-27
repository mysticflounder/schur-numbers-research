/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ModularSplitBound545
import ClassicalSchur.UnitFeasibility545
import ClassicalSchur.ModularModel545Row01
import ClassicalSchur.ModularModel545Row02
import ClassicalSchur.ModularModel545Row09

/-! Explicit witnesses for the split-record endpoint variation. The words
are the pattern 9 witnesses in `research/edit-bound-545/split-endpoints.tsv`;
the second changes both ends at 61, 79, 139, 175, 205 and 210. -/
namespace ClassicalSchur.SplitEndpointExamples
open Finset Locked545 Locked545.ImageCheck ModularSplitBound545
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def low : Nat → Fin 6 := readWord 0x14812e432b268450a4268b914919ad536a21c45c92460b5590a9b6436431b052648a489258ec8e90823412d4924a5ba5ab4d40b0a29012c362b455a6c90c60b6d90d034232491d0d864848880c92195335b34224492486040d6cd6a9b619142c221b058ac894d80ba190d8283314865a6a74b7484119249012852dd2d586490880a40961b15c92430521305b6c870c929b514e86c32449220c854da99ad9b2491324528206b16b964809a096910dc325325a6a05d4c87249195182ad353a5b9248c8681a114292ec323242440

def high : Nat → Fin 6 := readWord 0x14812e432b268450a4268b914919ad536a21c45c9246135590a9b6436491b052648a489258ec8e90823412d4924a5ba5ab4d40b8a29012c362b455a6c90c60b6d94d034232491d0d864848882492495335b34224492486040d6cd6a9b619142c221b058ac894d80ba190d8283314865a6a74b7484119249012852dd2d592492080a40961b15c92430521345b6c870c929b514e86c32449228c854da99ad9b2491324528206b16b964809a096910dc925325a6a05d4d07249195182ad353a5b9248c8681a114292ec323242440

def same1 : Nat → Fin 6 := readWord 0x14890e348422916db5db4d4a0a0a44871a4211088838c9152b6cb6db6db5504886441c64848406204371a165b6da2d0e824242025021b8d030281c0d824536d16daadae86812140e06c321a0a17034dbad4b6db6db436190d050b81a6dc6a19094e36edb6db45b6d0eb6e344c86271b6988cc4130586ed76db6db130db4c46620982c362311024215ba42b6db6834161b1188842138d821122048136b16db6da250846c10a1102409718501809155b6db2db2da1504b8c280c06049c609488a2254db5db6d0683024e304a440

def same2 : Nat → Fin 6 := readWord 0x14890e3484229b6db45b4d4a0a0a44871a4211088838c9155b6cb6cb6bb5504886441c64848406204362a165b6db2d0e824242025021b8d030281c0d8a45b6d96da84adc6812140e06c321a0a17034dbad5b6db6d7436190d050b81a6dc6a19094c36edb6db45b6d0eb6c344c86271b6988cc4130586edb6db6db538db4c46620982c362311024216ba6ab6db68b4161b1188842138d821122048136b16db6da250986c10a1102409718501809155aedb6db2da9504b8c280c06049c609488a2254db45b6da683024e304a440

theorem low_fixed : Completes cores[8]! low :=
  checkFixed_sound (by decide +kernel)
theorem high_fixed : Completes cores[8]! high :=
  checkFixed_sound (by decide +kernel)
theorem low_proper : SchurColoring 545 low :=
  checkProper_sound (by decide +kernel)
theorem high_proper : SchurColoring 545 high :=
  checkProper_sound (by decide +kernel)

def labels : Finset ℕ := {28, 33, 36, 102, 103, 142, 182, 233}
theorem low_labels : splitLabels low = labels := by decide +kernel
theorem high_labels : splitLabels high = labels := by decide +kernel

theorem same_record : splitLabels low = splitLabels high ∧
    ∀ p ∈ splitLabels low, low p = high p ∧ low (546-p) = high (546-p) := by
  refine ⟨low_labels.trans high_labels.symm, ?_⟩
  intro p hp
  rw [low_labels] at hp
  simp only [labels, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Evaluate only the finite rows certified complete for the ninth pattern. -/
def candidatePairs (w : Nat → Fin 6) : Finset (Nat × Nat) :=
  (Locked545.ModularModel.Row9.rows.toFinset.filter fun r =>
    546 < r.1 + r.2.1 ∧
      (Locked545.ModularModel.sites r).all (fun i => (w i).val == r.2.2)).image
        (fun r => (r.1, r.2.1))

theorem modularPairs_eq_candidatePairs {w : Nat → Fin 6}
    (hc : Completes cores[8]! w) (hp : SchurColoring 545 w) :
    modularPairs w = candidatePairs w := by
  ext ⟨x, y⟩
  rw [modularPairs_spec]
  change Locked545.ModularModel.ModularPair w x y ↔ _
  rw [Locked545.ModularModel.Row9.formula hc hp]
  simp only [candidatePairs, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hxy, c, hr, hh⟩
    refine ⟨(x, y, c), ⟨hr, hxy, ?_⟩, rfl⟩
    simpa [Locked545.ModularModel.holds, List.all_eq_true] using hh
  · rintro ⟨⟨a, b, c⟩, ⟨hr, hab, hh⟩, he⟩
    cases he
    refine ⟨hab, c, hr, ?_⟩
    simpa [Locked545.ModularModel.holds, List.all_eq_true] using hh

theorem low_pairs : modularPairs low =
    {(182, 444), (233, 364), (233, 513), (313, 313), (313, 444),
      (364, 404), (443, 443)} := by
  rw [modularPairs_eq_candidatePairs low_fixed low_proper]
  decide +kernel

theorem high_pairs : modularPairs high =
    {(182, 443), (182, 444), (233, 364), (233, 513), (313, 313),
      (313, 443), (313, 444), (364, 404), (404, 513), (443, 443),
      (443, 444), (443, 510), (513, 518)} := by
  rw [modularPairs_eq_candidatePairs high_fixed high_proper]
  decide +kernel

theorem low_count : (modularPairs low).card = 7 := by rw [low_pairs]; decide +kernel
theorem high_count : (modularPairs high).card = 13 := by rw [high_pairs]; decide +kernel

/-- All seven low-end sums persist; exactly six sums are lost from high to low. -/
theorem high_to_low_loss : modularPairs low ⊆ modularPairs high ∧
    (modularPairs high \ modularPairs low).card = 6 := by
  rw [low_pairs, high_pairs]
  decide +kernel

/-- The two further tabulated witnesses belong to patterns one and two. -/
theorem same1_fixed : Completes cores[0]! same1 :=
  checkFixed_sound (by decide +kernel)
theorem same2_fixed : Completes cores[1]! same2 :=
  checkFixed_sound (by decide +kernel)
theorem same1_proper : SchurColoring 545 same1 :=
  checkProper_sound (by decide +kernel)
theorem same2_proper : SchurColoring 545 same2 :=
  checkProper_sound (by decide +kernel)

def support20 : Finset ℕ :=
  {66, 74, 89, 113, 118, 124, 130, 163, 168, 171,
   177, 178, 181, 182, 183, 215, 227, 229, 266, 267}

theorem same1_support : splitLabels same1 = support20 := by decide +kernel
theorem same2_support : splitLabels same2 = support20 := by decide +kernel

def candidatesFor (rs : List Locked545.ModularModel.Row) (w : Nat → Fin 6) :
    Finset (Nat × Nat) :=
  (rs.toFinset.filter fun r => 546 < r.1 + r.2.1 ∧
    (Locked545.ModularModel.sites r).all (fun i => (w i).val == r.2.2)).image
      (fun r => (r.1, r.2.1))

theorem modularPairs_eq_candidatesFor (w : Nat → Fin 6)
    (rs : List Locked545.ModularModel.Row)
    (hf : ∀ x y, Locked545.ModularModel.ModularPair w x y ↔
      546 < x+y ∧ ∃ c, (x,y,c) ∈ rs ∧ Locked545.ModularModel.holds w (x,y,c)) :
    modularPairs w = candidatesFor rs w := by
  ext ⟨x, y⟩
  rw [modularPairs_spec]
  change Locked545.ModularModel.ModularPair w x y ↔ _
  rw [hf]
  simp only [candidatesFor, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hxy, c, hr, hh⟩
    refine ⟨(x, y, c), ⟨hr, hxy, ?_⟩, rfl⟩
    simpa [Locked545.ModularModel.holds, List.all_eq_true] using hh
  · rintro ⟨⟨a, b, c⟩, ⟨hr, hab, hh⟩, he⟩
    cases he
    refine ⟨hab, c, hr, ?_⟩
    simpa [Locked545.ModularModel.holds, List.all_eq_true] using hh

theorem same1_count : (modularPairs same1).card = 6 := by
  rw [modularPairs_eq_candidatesFor same1 _
    (Locked545.ModularModel.Row1.formula same1_fixed same1_proper)]
  decide +kernel

theorem same2_count : (modularPairs same2).card = 31 := by
  rw [modularPairs_eq_candidatesFor same2 _
    (Locked545.ModularModel.Row2.formula same2_fixed same2_proper)]
  decide +kernel

#print axioms low_fixed
#print axioms high_fixed
#print axioms low_proper
#print axioms high_proper
#print axioms same_record
#print axioms high_to_low_loss
#print axioms same1_fixed
#print axioms same2_fixed
#print axioms same1_proper
#print axioms same2_proper
#print axioms same1_support
#print axioms same2_support
#print axioms same1_count
#print axioms same2_count

end ClassicalSchur.SplitEndpointExamples
