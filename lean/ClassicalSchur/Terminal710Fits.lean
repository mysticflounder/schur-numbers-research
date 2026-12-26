/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Terminal710Defs
import ClassicalSchur.TerminalTokens546

namespace ClassicalSchur.Terminal710
open Finset

def InCell (c : Cell) (x : Nat) : Prop := c.a ≤ x ∧ x ≤ c.b ∧ x % 2 = c.a % 2

inductive Fits : List Cell → Finset Nat → Prop
  | nil : Fits [] ∅
  | cons {c : Cell} {s : List Cell} {U V : Finset Nat}
      (hc : U.card = c.n) (hu : ∀ x ∈ U, InCell c x) (hd : Disjoint U V)
      (hs : Fits s V) : Fits (c :: s) (U ∪ V)

end ClassicalSchur.Terminal710
