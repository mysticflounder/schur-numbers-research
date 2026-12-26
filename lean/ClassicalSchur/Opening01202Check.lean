/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClassicalSchur.UnitImageCheck545

/-!
# Checking cropped unit-image obstructions

Source pins are indexed by positive sites. The head indices in a certificate
are zero-based offsets, so offset i denotes image site i + 1. The two kinds
of sum leaves have different cutoffs. The image tail beyond n is never tested.
-/

namespace ClassicalSchur.Locked545

/-- Equality pattern of the initial sites, independent of the actual colour names. -/
def HasOpening (p : List Nat) (w : Nat → Fin 6) : Prop :=
  ∀ i j : Nat, i < p.length → j < p.length → (w (i + 1) = w (j + 1) ↔ p[i]? = p[j]?)

namespace OpeningCheck

open ImageCheck

inductive Refutation where
  | head (i j c d : Nat)
  | source (a b c : Nat)
  | image (a b c : Nat)
  | branch (x : Nat) (t0 t1 t2 t3 t4 t5 : Refutation)

def clash (f : Nat → Nat) (n m a b c : Nat) : Bool :=
  (0 < a) && (0 < b) && (a + b ≤ n) && (c < 6) &&
    m.testBit (6 * f a + c) && m.testBit (6 * f b + c) && m.testBit (6 * f (a + b) + c)

def verify (p : List Nat) (n u m : Nat) : Refutation → Bool
  | .head i j c d =>
    (i < p.length) && (j < p.length) && (c < 6) && (d < 6) &&
      m.testBit (6 * (u * (i + 1) % 546) + c) &&
      m.testBit (6 * (u * (j + 1) % 546) + d) &&
      decide (¬ (c = d ↔ p[i]? = p[j]?))
  | .source a b c => clash id 545 m a b c
  | .image a b c => clash (fun i => u * i % 546) n m a b c
  | .branch x t0 t1 t2 t3 t4 t5 =>
    verify p n u (addPin m x 0) t0 && verify p n u (addPin m x 1) t1 &&
    verify p n u (addPin m x 2) t2 && verify p n u (addPin m x 3) t3 &&
    verify p n u (addPin m x 4) t4 && verify p n u (addPin m x 5) t5

def verifyRow (p : List Nat) (n m : Nat) : List Nat → List Refutation → Bool
  | [], [] => true
  | u :: us, t :: ts => verify p n u m t && verifyRow p n m us ts
  | _, _ => false

def Refuted (p : List Nat) (n : Nat) (K : List Nat) : Prop :=
  ∃ ts, verifyRow p n (pinMask K) units ts = true

end OpeningCheck

end ClassicalSchur.Locked545
