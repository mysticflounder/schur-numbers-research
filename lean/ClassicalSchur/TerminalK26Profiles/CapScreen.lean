/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.CapBase

namespace Capacity26

/-- Necessary conditions for a profile, with i,j small counts. -/
def globalSat (q r s : ℕ) : Bool :=
  let a := 25-q-r
  let b := q-s
  let o := r+s
  let e := a+b
  decide (1 ≤ q ∧ o ≠ 19 ∧
    544+2*s*b ≤ 4*o+4*o*e+2*e ∧
    544+s*(s+1)+b*(b+1) ≤ 6*e+2*o*o+2*e*e)

def localSat (q r s i j : ℕ) : Bool :=
  let a := 25-q-r
  let b := q-s
  decide (136+i*j ≤ (r+s)+r*a+(r+i)*b+(a+j)*s ∧
    272+i*(i+1)+j*(j+1) ≤ 2*(a+b)+r*(r+1)+a*(a+1)+
      2*((r+i)*s+(a+j)*b))

def keep (q r s : ℕ) : Bool :=
  globalSat q r s &&
    (List.range (r+1)).any fun i => (List.range (25-q-r+1)).any fun j => localSat q r s i j

def surviving (q : ℕ) : List (ℕ × ℕ) :=
  (List.range (25-q+1)).flatMap fun r =>
    ((List.range (q+1)).filter fun s => keep q r s).map fun s => (r,s)

def remaining : List (ℕ × ℕ × ℕ) :=
  (List.range 15).flatMap fun q => (surviving q).map fun x => (q,x)

end Capacity26
