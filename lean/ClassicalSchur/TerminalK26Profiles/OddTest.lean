/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.OddBase

namespace OddAudit

def weight (code x : ℕ) : ℕ := (code >>> (12*x)) % 4096

def pay (n : ℕ) (b : List ℕ) (code x : ℕ) : ℕ :=
  weight code x + weight code ((n-x) % n) +
    (b.map fun y => weight code ((x+2*y) % n) + weight code ((x+2*n-2*y) % n)).sum

def bad (n : ℕ) (b : List ℕ) (code p limit : ℕ) : Bool :=
  let left := (273 / n) * ((List.range n).map (weight code)).sum
  let right := weight code 0 + (b.map fun y => weight code ((n-y) % n)).sum
  decide (right ≤ left + p*4096) &&
  decide (19 * limit < (left + p*4096 - right) % p) &&
  (List.range n).all fun x => decide (pay n b code x % p ≤ limit)

end OddAudit
