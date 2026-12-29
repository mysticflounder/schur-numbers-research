/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace Capacity26
open Finset

def Covered (B : Finset ℕ) (z : ℕ) : Prop :=
  z ∈ B ∨ (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
    (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B

def mark (h : Bool) (p z : ℕ) : ℕ :=
  if (if h then 274 else 1) ≤ z ∧ z ≤ 545 ∧ z ≠ 273 ∧ z % 2 = p then 1 else 0

def one (h : Bool) (p x : ℕ) : ℕ :=
  2 * mark h p x + 2 * mark h p (546-x) +
    (if x%2 = 0 then 2 * mark h p (x/2) else 0) + mark h p (2*x)

def two (h : Bool) (p x y : ℕ) : ℕ := mark h p (x+y) + mark h p (Nat.dist x y)

def hits (h : Bool) (p : ℕ) (A : Finset ℕ) : ℕ :=
  (∑ x ∈ A, one h p x) + ∑ x ∈ A, ∑ y ∈ A, two h p x y

def tag (x : ℕ) : ℕ :=
  (if x % 2 = 1 then 0 else 3) + (if x ≤ 135 then 0 else if x ≤ 272 then 1 else 2)

def occ (A : Finset ℕ) (c : ℕ) := (A.filter fun x => tag x = c).card

def parity (c : ℕ) : ℕ := if c < 3 then 1 else 0
def level (c : ℕ) : ℕ := if c < 3 then c else c-3

def first (h : Bool) (p c : ℕ) : ℕ :=
  if h then (if parity c = p then 2 else 0) + (if p = 0 ∧ level c = 1 then 1 else 0)
  else (if parity c = p then 4 else 0) + (if parity c = 0 then 2 else 0) +
    (if p = 0 ∧ level c < 2 then 1 else 0)

def second (h : Bool) (p c d : ℕ) : ℕ :=
  if (parity c + parity d) % 2 ≠ p then 0 else
    if h then
      if level c = 2 ∧ level d = 2 then 0
      else if level c < 2 ∧ level d < 2 then
        if level c = 0 ∧ level d = 0 then 0 else 1
      else if level c = 0 ∨ level d = 0 then 2 else 1
    else if level c = 2 ∧ level d = 2 then 1 else 2

def extra (h : Bool) (p : ℕ) := if h = false ∧ p = 0 then 1 else 0

def row (n f : ℕ → ℕ) : ℕ :=
  n 0 * f 0 + n 1 * f 1 + n 2 * f 2 + n 3 * f 3 + n 4 * f 4 + n 5 * f 5

def bound (h : Bool) (p : ℕ) (n : ℕ → ℕ) : ℕ :=
  row n (first h p) + row n (fun c => row n (second h p c))

end Capacity26
