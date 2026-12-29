/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OddAudit

open Finset

def Possible (n : ℕ) (b : List ℕ) : Prop :=
  ∃ a : List ℕ, a.length = 19 ∧ (∀ x ∈ a, x < n) ∧
    ∀ w : ℕ → ℕ, (273 / n) * (∑ z ∈ range n, w z) =
      w 0 + (b.map fun y => w ((n-y) % n)).sum +
        (a.map fun x => w x + w ((n-x) % n) +
          (b.map fun y => w ((x+2*y) % n) + w ((x+2*n-2*y) % n)).sum).sum

def cost (u : ℕ) (b : List ℕ) : ℕ := (b.map fun y => 8 ^ (u*y % 13)).sum

def Normal (b : List ℕ) : Prop := ∀ u : ℕ, 1 ≤ u → u ≤ 12 → cost 1 b ≤ cost u b

end OddAudit
