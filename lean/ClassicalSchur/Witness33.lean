/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.FourSiteObstruction

/-! # The 158-site prefix of fork witness 33

The literal prefix below is witness 33 from `coloring-model/fork-witnesses.jsonl`.
A purported proper word matching it through site 158 cannot reach site 180.
All displayed bans come from two prefix sites of the same colour whose sum is
one of 165, 174, 179, 180. -/

namespace ClassicalSchur.FourSiteObstruction

/-- Recorded prefix, indexed from site 1 by `witness33Colour`. -/
def witness33Prefix : List (Fin 6) := [
  0, 1, 1, 2, 2, 2, 1, 3, 4, 0, 1, 1, 3, 2, 2, 2, 1, 3, 4, 4,
  0, 4, 3, 3, 4, 4, 2, 0, 3, 4, 1, 0, 5, 3, 3, 1, 1, 2, 0, 3,
  1, 5, 0, 5, 3, 1, 2, 0, 2, 3, 1, 0, 5, 0, 3, 1, 0, 2, 0, 2,
  3, 4, 0, 5, 1, 3, 4, 0, 2, 1, 3, 4, 4, 4, 1, 3, 3, 4, 0, 1,
  5, 3, 3, 1, 1, 2, 3, 3, 1, 1, 5, 5, 3, 1, 2, 5, 2, 3, 5, 5,
  5, 5, 3, 1, 4, 2, 5, 2, 1, 1, 5, 5, 5, 3, 2, 5, 2, 1, 3, 4,
  5, 5, 1, 1, 3, 5, 5, 1, 0, 3, 5, 1, 1, 2, 3, 3, 5, 1, 5, 3,
  3, 1, 2, 0, 2, 3, 5, 5, 0, 5, 3, 1, 0, 2, 0, 3, 1, 4
]

/-- The choice at zero and beyond 158 is immaterial to the statement. -/
def witness33Colour (site : Nat) : Fin 6 :=
  witness33Prefix[site - 1]?.getD 0

/-- The word retains the given prefix at the positive sites 1 to 158. -/
def AgreesWitness33 (word : Nat → Fin 6) : Prop :=
  ∀ site, 0 < site → site ≤ 158 → word site = witness33Colour site

/-- A pair of equally coloured prefix sites excludes their colour at the sum. -/
theorem witness33_excludes_sum {word : Nat → Fin 6} (proper : SchurColoring 180 word)
    (agrees : AgreesWitness33 word) {a b : Nat} {colour : Fin 6}
    (ha : 0 < a) (haN : a ≤ 158) (hb : 0 < b) (hbN : b ≤ 158)
    (hab : a + b ≤ 180)
    (hca : witness33Colour a = colour) (hcb : witness33Colour b = colour) :
    word (a + b) ≠ colour := by
  have hwa : word a = colour := (agrees a ha haN).trans hca
  have hwb : word b = colour := (agrees b hb hbN).trans hcb
  intro heq
  exact proper a b ha hb hab (hwa.trans hwb.symm) (heq.trans hwa.symm)

/-- The 158-site witness prefix cannot be extended to a proper word through 180. -/
theorem witness33_no_extension {word : Nat → Fin 6} (proper : SchurColoring 180 word)
    (agrees : AgreesWitness33 word) : False := by
  have domain165 : word 165 = 2 ∨ word 165 = 4 := by
    have ban0 : word 165 ≠ 0 := by
      simpa using (witness33_excludes_sum proper agrees (a := 10) (b := 155)
        (colour := 0) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban1 : word 165 ≠ 1 := by
      simpa using (witness33_excludes_sum proper agrees (a := 37) (b := 128)
        (colour := 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban3 : word 165 ≠ 3 := by
      simpa using (witness33_excludes_sum proper agrees (a := 24) (b := 141)
        (colour := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban5 : word 165 ≠ 5 := by
      simpa using (witness33_excludes_sum proper agrees (a := 44) (b := 121)
        (colour := 5) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    generalize h : word 165 = value
    fin_cases value <;> simp_all
  have domain174 : word 174 = 2 ∨ word 174 = 4 := by
    have ban0 : word 174 ≠ 0 := by
      simpa using (witness33_excludes_sum proper agrees (a := 21) (b := 153)
        (colour := 0) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban1 : word 174 ≠ 1 := by
      simpa using (witness33_excludes_sum proper agrees (a := 17) (b := 157)
        (colour := 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban3 : word 174 ≠ 3 := by
      simpa using (witness33_excludes_sum proper agrees (a := 18) (b := 156)
        (colour := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban5 : word 174 ≠ 5 := by
      simpa using (witness33_excludes_sum proper agrees (a := 53) (b := 121)
        (colour := 5) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    generalize h : word 174 = value
    fin_cases value <;> simp_all
  have domain179 : word 179 = 0 ∨ word 179 = 2 := by
    have ban1 : word 179 ≠ 1 := by
      simpa using (witness33_excludes_sum proper agrees (a := 37) (b := 142)
        (colour := 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban3 : word 179 ≠ 3 := by
      simpa using (witness33_excludes_sum proper agrees (a := 23) (b := 156)
        (colour := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban4 : word 179 ≠ 4 := by
      simpa using (witness33_excludes_sum proper agrees (a := 74) (b := 105)
        (colour := 4) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban5 : word 179 ≠ 5 := by
      simpa using (witness33_excludes_sum proper agrees (a := 42) (b := 137)
        (colour := 5) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    generalize h : word 179 = value
    fin_cases value <;> simp_all
  have domain180 : word 180 = 0 ∨ word 180 = 2 := by
    have ban1 : word 180 ≠ 1 := by
      simpa using (witness33_excludes_sum proper agrees (a := 56) (b := 124)
        (colour := 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban3 : word 180 ≠ 3 := by
      simpa using (witness33_excludes_sum proper agrees (a := 24) (b := 156)
        (colour := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban4 : word 180 ≠ 4 := by
      simpa using (witness33_excludes_sum proper agrees (a := 22) (b := 158)
        (colour := 4) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    have ban5 : word 180 ≠ 5 := by
      simpa using (witness33_excludes_sum proper agrees (a := 33) (b := 147)
        (colour := 5) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
    generalize h : word 180 = value
    fin_cases value <;> simp_all
  have color9 : word 9 = 4 := by
    rw [agrees 9 (by decide) (by decide)]
    decide
  have color1 : word 1 = 0 := by
    rw [agrees 1 (by decide) (by decide)]
    decide
  have color14 : word 14 = 2 := by
    rw [agrees 14 (by decide) (by decide)]
    decide
  have color15 : word 15 = 2 := by
    rw [agrees 15 (by decide) (by decide)]
    decide
  have color5 : word 5 = 2 := by
    rw [agrees 5 (by decide) (by decide)]
    decide
  have color6 : word 6 = 2 := by
    rw [agrees 6 (by decide) (by decide)]
    decide
  exact recorded_configuration_no_extension proper domain165 domain174 domain179.symm domain180.symm
    color9 color1 color14 color15 color5 color6

end ClassicalSchur.FourSiteObstruction
