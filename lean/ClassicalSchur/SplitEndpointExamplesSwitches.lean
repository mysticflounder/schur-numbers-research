/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SplitEndpointExamples

/-! The 64 independent paired switches in the pattern-nine endpoint family. -/
namespace ClassicalSchur.SplitEndpointExamples.Switches
open Finset Locked545 Locked545.ImageCheck ModularSplitBound545
set_option maxRecDepth 12000
set_option maxHeartbeats 40000000

def baseCode : Nat := 0x14812e432b268450a4268b914919ad536a21c45c92460b5590a9b6436431b052648a489258ec8e90823412d4924a5ba5ab4d40b0a29012c362b455a6c90c60b6d90d034232491d0d864848880c92195335b34224492486040d6cd6a9b619142c221b058ac894d80ba190d8283314865a6a74b7484119249012852dd2d586490880a40961b15c92430521305b6c870c929b514e86c32449220c854da99ad9b2491324528206b16b964809a096910dc325325a6a05d4c87249195182ad353a5b9248c8681a114292ec323242440

def mask0 : Nat := 0x18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000
def mask1 : Nat := 0xa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000000000000000000000000000000000000000
def mask2 : Nat := 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mask3 : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mask4 : Nat := 0x28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mask5 : Nat := 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def code (n : Nat) : Nat :=
  baseCode ^^^ (if n.testBit 0 then mask0 else 0) ^^^ (if n.testBit 1 then mask1 else 0) ^^^ (if n.testBit 2 then mask2 else 0) ^^^ (if n.testBit 3 then mask3 else 0) ^^^ (if n.testBit 4 then mask4 else 0) ^^^ (if n.testBit 5 then mask5 else 0)

def word (n : Nat) : Nat → Fin 6 := readWord (code n)

def bits (n : Nat) : Nat :=
  (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 1 else 0) +
  (if n.testBit 2 then 1 else 0) + (if n.testBit 3 then 1 else 0) +
  (if n.testBit 4 then 1 else 0) + (if n.testBit 5 then 1 else 0)

def recordSites : List Nat := [28, 33, 36, 102, 103, 142, 182, 233]

def check (n : Nat) : Bool :=
  let w := word n
  checkFixed w 1 cores[8]! && checkProper w && decide (splitLabels w = labels) &&
    recordSites.all (fun p => decide (w p = low p ∧ w (546-p) = low (546-p))) &&
    decide ((candidatePairs w).card = 7 + bits n)

private theorem check0 : (List.range' 0 8).all check = true := by decide +kernel
private theorem check1 : (List.range' 8 8).all check = true := by decide +kernel
private theorem check2 : (List.range' 16 8).all check = true := by decide +kernel
private theorem check3 : (List.range' 24 8).all check = true := by decide +kernel
private theorem check4 : (List.range' 32 8).all check = true := by decide +kernel
private theorem check5 : (List.range' 40 8).all check = true := by decide +kernel
private theorem check6 : (List.range' 48 8).all check = true := by decide +kernel
private theorem check7 : (List.range' 56 8).all check = true := by decide +kernel

/-- Every selection of the six paired switches preserves properness and the
split record, and each selected switch adds one wrapped monochromatic sum. -/
theorem all_switches (n : Nat) (hn : n < 64) :
    Completes cores[8]! (word n) ∧ SchurColoring 545 (word n) ∧
    splitLabels (word n) = labels ∧
    (∀ p ∈ labels, word n p = low p ∧ word n (546-p) = low (546-p)) ∧
    (modularPairs (word n)).card = 7 + bits n := by
  have ha : ((List.range' 0 8) ++ (List.range' 8 8) ++ (List.range' 16 8) ++
      (List.range' 24 8) ++ (List.range' 32 8) ++ (List.range' 40 8) ++
      (List.range' 48 8) ++ (List.range' 56 8)).all check = true := by
    simp [List.all_append, check0, check1, check2, check3, check4, check5, check6, check7]
  have hm : n ∈ (List.range' 0 8) ++ (List.range' 8 8) ++ (List.range' 16 8) ++
      (List.range' 24 8) ++ (List.range' 32 8) ++ (List.range' 40 8) ++
      (List.range' 48 8) ++ (List.range' 56 8) := by
    simp only [List.mem_append, List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp ha n hm
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hf, hp⟩, hl⟩, hr⟩, hc⟩ := h
  have hfixed := checkFixed_sound hf
  have hproper := checkProper_sound hp
  refine ⟨hfixed, hproper, hl, ?_, ?_⟩
  · intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp hr p (by simpa [recordSites, labels] using hp))
  · rw [modularPairs_eq_candidatePairs hfixed hproper]
    exact hc

/-- The new summand pairs contributed by the selected paired switches. -/
def additions (n : Nat) : Finset (Nat × Nat) :=
  (if n.testBit 0 then {(513, 518)} else ∅) ∪
  (if n.testBit 1 then {(182, 443)} else ∅) ∪
  (if n.testBit 2 then {(443, 510)} else ∅) ∪
  (if n.testBit 3 then {(404, 513)} else ∅) ∪
  (if n.testBit 4 then {(443, 444)} else ∅) ∪
  (if n.testBit 5 then {(313, 443)} else ∅)

private def basePairs : Finset (Nat × Nat) :=
  {(182, 444), (233, 364), (233, 513), (313, 313), (313, 444),
    (364, 404), (443, 443)}

private def pairCheck (n : Nat) : Bool :=
  decide (candidatePairs (word n) = basePairs ∪ additions n)

private theorem pairCheck0 : (List.range' 0 8).all pairCheck = true := by decide +kernel
private theorem pairCheck1 : (List.range' 8 8).all pairCheck = true := by decide +kernel
private theorem pairCheck2 : (List.range' 16 8).all pairCheck = true := by decide +kernel
private theorem pairCheck3 : (List.range' 24 8).all pairCheck = true := by decide +kernel
private theorem pairCheck4 : (List.range' 32 8).all pairCheck = true := by decide +kernel
private theorem pairCheck5 : (List.range' 40 8).all pairCheck = true := by decide +kernel
private theorem pairCheck6 : (List.range' 48 8).all pairCheck = true := by decide +kernel
private theorem pairCheck7 : (List.range' 56 8).all pairCheck = true := by decide +kernel

/-- Each selected switch adds exactly its listed pair, preserving all seven
base pairs and introducing no other modular sums. -/
theorem exact_pairs (n : Nat) (hn : n < 64) :
    modularPairs (word n) = modularPairs low ∪ additions n := by
  have ha : ((List.range' 0 8) ++ (List.range' 8 8) ++ (List.range' 16 8) ++
      (List.range' 24 8) ++ (List.range' 32 8) ++ (List.range' 40 8) ++
      (List.range' 48 8) ++ (List.range' 56 8)).all pairCheck = true := by
    simp [List.all_append, pairCheck0, pairCheck1, pairCheck2, pairCheck3,
      pairCheck4, pairCheck5, pairCheck6, pairCheck7]
  have hm : n ∈ (List.range' 0 8) ++ (List.range' 8 8) ++ (List.range' 16 8) ++
      (List.range' 24 8) ++ (List.range' 32 8) ++ (List.range' 40 8) ++
      (List.range' 48 8) ++ (List.range' 56 8) := by
    simp only [List.mem_append, List.mem_range'_1]
    omega
  have hpairs := of_decide_eq_true (List.all_eq_true.mp ha n hm)
  have hword := all_switches n hn
  rw [modularPairs_eq_candidatePairs hword.1 hword.2.1, low_pairs]
  exact hpairs

#print axioms all_switches
#print axioms exact_pairs
end ClassicalSchur.SplitEndpointExamples.Switches
