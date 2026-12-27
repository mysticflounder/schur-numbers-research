/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Base
import ClassicalSchur.SiteBitTest

/-!
# Modular witnesses for six deletions of the Rule 90 intersection

Each row in `research/rule90-546/residues.txt` assigns the nonzero residues
of a modulus in order. Tiling one row and restricting to the 375 sites
leaves a single hole. Both coverage and the ordinary sum test are checked
directly on the lifted masks.
-/

namespace ClassicalSchur.Rule90

open IndependentSites

/-- 68 blocks with residues 0 and 4 through 7, plus the first 35 occurrences
of residue 1. Include 544 and drop 0. -/
private def siteBits : ℕ :=
  ((256^68 - 1) / 255) * 241 + ((256^35 - 1) / 255) * 2 + 2^544 - 1

private def tile (m : ℕ) (w : String) (c : Fin 5) : ℕ :=
  let row := w.toList.foldr (fun d a => (a <<< 1) + if d.toNat == 48+c.val then 2 else 0) 0
  siteBits &&& (row + (row <<< m) + (row <<< (2*m)) + (row <<< (3*m)))

private def readColour (masks : Fin 5 → ℕ) (i : ℕ) : Fin 5 :=
  if (masks 0).testBit i then 0
  else if (masks 1).testBit i then 1
  else if (masks 2).testBit i then 2
  else if (masks 3).testBit i then 3
  else 4

private def Covered (h : ℕ) (masks : Fin 5 → ℕ) : Prop :=
  ∀ i : Fin 545, 1 ≤ i.val → i.val ≠ h →
    (i.val % 8 = 0 ∨ 4 ≤ i.val % 8 ∨ (i.val % 8 = 1 ∧ i.val ≤ 280)) →
    (masks (readColour masks i.val)).testBit i.val = true

private theorem erase_proper (h : ℕ) (masks : Fin 5 → ℕ)
    (cover : Covered h masks) (safe : ∀ c, sumFreeBits (masks c) 544 = true) :
    Proper (D.erase h) (readColour masks) := by
  let L : ℕ → Finset (Fin 5) := fun i =>
    if i ∈ D.erase h then {readColour masks i} else ∅
  have test : TripleTest 544 L := by
    refine bit_test L masks ?_ safe
    intro i _ c hc
    by_cases hi : i ∈ D.erase h
    · simp only [L, hi, ↓reduceIte, Finset.mem_singleton] at hc
      subst c
      obtain ⟨hne, hD⟩ := Finset.mem_erase.mp hi
      obtain ⟨hlo, hhi, hres⟩ := (mem_D i).mp hD
      exact cover ⟨i, by omega⟩ hlo hne hres
    · simp only [L, hi, ↓reduceIte] at hc
      exact absurd hc (Finset.notMem_empty _)
  intro x hx y hy hz hxy hxz
  have xpos := ((mem_D x).mp (Finset.mem_erase.mp hx).2).1
  have ypos := ((mem_D y).mp (Finset.mem_erase.mp hy).2).1
  have top := ((mem_D _).mp (Finset.mem_erase.mp hz).2).2.1
  apply test x y xpos ypos top (readColour masks x)
  · simp only [L, hx, ↓reduceIte, Finset.mem_singleton]
  · simp only [L, hy, ↓reduceIte, Finset.mem_singleton, hxy]
  · simp only [L, hz, ↓reduceIte, Finset.mem_singleton, hxz]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def masks137 := tile 137
  "0102020304014312243134143221143313202010303040204040431242203011423223241103022421340404020403030102023133411223414313422134104030202010"

theorem erase137 : ∃ c, Proper (D.erase 137) c := by
  refine ⟨_, erase_proper 137 masks137 ?_ ?_⟩
  · unfold Covered
    decide +kernel
  · decide +kernel

private def masks145 := tile 145
  "010201130202342133011321123224244110311032102020444030403040132211443443344344112231040304030444020201230113011442422321123110331243202031102010"

theorem erase145 : ∃ c, Proper (D.erase 145) c := by
  refine ⟨_, erase_proper 145 masks145 ?_ ?_⟩
  · unfold Covered
    decide +kernel
  · decide +kernel

private def masks161 := tile 161
  "0102010321234110312041322134430341034122213401140144422221103210314421320313241331423130231244130123011222244410411043122214301430344312231402130114321230102010"

theorem erase161 : ∃ c, Proper (D.erase 161) c := by
  refine ⟨_, erase_proper 161 masks161 ?_ ?_⟩
  · unfold Covered
    decide +kernel
  · decide +kernel

private def masks278 := tile 139
  "010201033332311440424010423030301021204112212303020104020201144242413314242441102020401020303212211402120103030324010424044113233330102010"

theorem erase278 : ∃ c, Proper (D.erase 278) c := by
  refine ⟨_, erase_proper 278 masks278 ?_ ?_⟩
  · unfold Covered
    decide +kernel
  · decide +kernel

private def masks294 := tile 147
  "01020303010212010303032104414214041204240144042404323323120114213333132122123133331241102132332341424044104240214041241440123030301021201030302010"

theorem erase294 : ∃ c, Proper (D.erase 294) c := by
  refine ⟨_, erase_proper 294 masks294 ?_ ?_⟩
  · unfold Covered
    decide +kernel
  · decide +kernel

private def masks310 := tile 155
  "0102022323431041102222343333331322224404440444022401140114011222203030303012222103030303022221104110411042204440444044222231333333432222011401343232202010"

theorem erase310 : ∃ c, Proper (D.erase 310) c := by
  refine ⟨_, erase_proper 310 masks310 ?_ ?_⟩
  · unfold Covered
    decide +kernel
  · decide +kernel

end ClassicalSchur.Rule90
