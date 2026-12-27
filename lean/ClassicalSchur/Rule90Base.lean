/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Mathlib

/-! The domain common to Rule 90 complements 6–39, as specified in
`research/rule90-546/intersection.md`. -/

namespace ClassicalSchur.Rule90

def D : Finset ℕ := (Finset.Icc 1 544).filter fun x =>
  x % 8 = 0 ∨ 4 ≤ x % 8 ∨ (x % 8 = 1 ∧ x ≤ 280)

theorem mem_D (x : ℕ) : x ∈ D ↔ 1 ≤ x ∧ x ≤ 544 ∧
    (x % 8 = 0 ∨ 4 ≤ x % 8 ∨ (x % 8 = 1 ∧ x ≤ 280)) := by
  simp only [D, Finset.mem_filter, Finset.mem_Icc, and_assoc]

def Proper (S : Finset ℕ) (c : ℕ → Fin 5) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → c x = c y → c x = c (x+y) → False

/-- Three bits per site of `research/rule90-546/near-375.txt`, padded with
zero outside D. Site x starts at bit 3x. -/
def nearPacked : ℕ := 0x485800465800485800464200464100485100484100484900484900480900480900480900488900490800490800490800490000490200490300091300292300392300392300392300392300392300392300392300392000392000392200392300392300392301392300392300392300392300392301392300b92300b52300b12200b12400b12400a1240083240083240082e40102e40022a40012240012240012240192a401906401906401906401946401966401a64c01864c01866401864c01868c01a60c01a60c01a60c018

def near (x : ℕ) : Fin 5 :=
  ⟨((nearPacked >>> (3*x)) % 8) % 5, Nat.mod_lt _ (by decide)⟩

end ClassicalSchur.Rule90
