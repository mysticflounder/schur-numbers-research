/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Mathlib

/-! Disjoint translated patterns for the 103 signed sites in the
Rule 90 intersection. See `research/rule90-546/intersection.md`. -/

namespace ClassicalSchur.Rule90.Signed

def tri (p a b : ℕ) : ℕ := (1 <<< p) ||| (1 <<< a) ||| (1 <<< b)

def pack (shape : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, need => need == 0
  | fuel+1, i, used, need =>
    if need == 0 then true else
    let next := shape <<< i
    if next >= (1 <<< 103) then false
    else if next &&& used == 0 then pack shape fuel (i+1) (used ||| next) (need-1)
    else pack shape fuel (i+1) used need

def ok (shape : ℕ) := pack shape 103 0 0 8

def along (p a b d : ℕ) := tri p a b ||| (tri p a b <<< d)

def across (x y : ℕ) := tri x 0 (x+y) ||| (tri y 0 (x+y) <<< (2*x))

def inward (x y : ℕ) := (tri 0 x (x+y) <<< x) ||| tri (x+y) 0 y

def check (x y : ℕ) : Bool :=
  (ok (along x 0 (x+y) (x+y)) || ok (across x y) || ok (across y x)) &&
  (ok (along 0 x (x+y) y) || ok (inward x y))

def row (x : ℕ) := (List.range (45-x)).all fun i => check x (i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packed : ((List.range 44).all fun i => row (i+1)) = true := by decide +kernel

end ClassicalSchur.Rule90.Signed
