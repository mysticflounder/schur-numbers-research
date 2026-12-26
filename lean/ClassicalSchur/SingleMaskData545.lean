import ClassicalSchur.ColouringRules
import ClassicalSchur.UnitImageCheck545

/-!
# The 420 fixed sites in the reference orientation

Source: schur-numbers f171975fc, s6-start-policy-2026-12-26/family,
`evidence/opening/transport-check.json`. The reference is pattern 4.
The digits follow `LockedData545`. Positions begin at 1 and 6 denotes a hole.
-/

namespace ClassicalSchur.Locked545.SingleMask

def mask : List Nat :=
  [6, 0, 6, 1, 2, 3, 6, 4, 5, 5, 2, 0, 4, 5, 1, 0, 4, 1, 4, 1, 6, 6, 6, 2, 3, 1, 5, 4, 1, 2, 0, 1,
   4, 6, 0, 2, 1, 2, 5, 0, 0, 2, 4, 6, 1, 5, 3, 1, 4, 0, 1, 3, 4, 0, 2, 3, 5, 4, 6, 0, 2, 1, 6, 4,
   5, 3, 6, 0, 4, 6, 3, 5, 6, 4, 3, 5, 6, 6, 6, 3, 1, 3, 5, 6, 4, 6, 0, 5, 6, 2, 5, 1, 3, 4, 6, 6,
   6, 6, 4, 6, 3, 2, 1, 2, 6, 0, 5, 2, 4, 4, 1, 2, 5, 1, 6, 0, 3, 2, 5, 4, 2, 1, 0, 2, 6, 5, 2, 1,
   0, 6, 2, 5, 6, 0, 4, 1, 2, 5, 1, 4, 1, 0, 2, 1, 4, 4, 1, 0, 6, 6, 6, 1, 0, 5, 1, 4, 5, 6, 0, 4,
   4, 5, 1, 2, 3, 6, 0, 6, 6, 2, 4, 0, 5, 6, 5, 4, 6, 0, 3, 1, 4, 1, 2, 3, 6, 6, 4, 6, 3, 2, 6, 4,
   1, 5, 0, 6, 2, 3, 1, 3, 6, 4, 6, 6, 6, 5, 6, 3, 2, 1, 3, 4, 5, 0, 2, 4, 4, 6, 3, 3, 1, 4, 6, 6,
   5, 1, 4, 4, 1, 3, 5, 6, 0, 2, 1, 5, 6, 6, 3, 6, 0, 6, 6, 5, 1, 2, 0, 6, 3, 2, 1, 4, 4, 1, 5, 2,
   6, 4, 1, 0, 0, 6, 2, 4, 6, 0, 6, 4, 2, 1, 2, 5, 6, 5, 2, 1, 2, 4, 6, 0, 6, 4, 2, 6, 0, 0, 1, 4,
   6, 2, 5, 1, 4, 4, 1, 2, 3, 6, 0, 2, 1, 5, 6, 6, 0, 6, 3, 6, 6, 5, 1, 2, 0, 6, 5, 3, 1, 4, 4, 1,
   5, 6, 6, 4, 1, 3, 3, 6, 4, 4, 2, 0, 5, 4, 3, 1, 2, 3, 6, 5, 6, 6, 6, 6, 6, 3, 1, 3, 2, 6, 0, 5,
   1, 4, 6, 2, 3, 6, 4, 6, 6, 3, 2, 6, 4, 1, 3, 0, 6, 4, 5, 6, 5, 0, 4, 2, 6, 6, 0, 6, 3, 2, 1, 5,
   4, 4, 0, 6, 5, 4, 1, 5, 0, 1, 6, 6, 6, 0, 1, 4, 4, 1, 2, 0, 1, 4, 1, 5, 2, 1, 4, 0, 6, 5, 2, 6,
   0, 1, 2, 5, 6, 2, 0, 1, 2, 4, 5, 2, 3, 0, 6, 1, 5, 2, 1, 4, 4, 2, 5, 0, 4, 2, 1, 2, 3, 6, 4, 6,
   6, 6, 6, 4, 3, 1, 5, 2, 6, 5, 0, 6, 4, 6, 5, 3, 1, 3, 6, 6, 6, 5, 3, 4, 6, 5, 3, 6, 4, 0, 6, 3,
   5, 4, 3, 1, 2, 0, 6, 4, 5, 3, 2, 0, 4, 3, 1, 0, 4, 1, 3, 5, 1, 6, 6, 2, 0, 0, 5, 2, 1, 2, 0, 6,
   4, 1, 0, 2, 1, 4, 5, 1, 3, 2, 6, 0, 6, 1, 4, 1, 4, 0, 1, 5, 4, 0, 2, 5, 5, 4, 6, 3, 2, 1, 6, 0,
   6]

theorem mask_size : mask.length = 545 ∧ (mask.filter (· < 6)).length = 420 := by
  decide +kernel

/-- Source multipliers for the placements in the 23 named families. -/
def viable : List Nat :=
  [1, 25, 55, 61, 73, 85, 145, 187, 205, 277, 319, 331, 349, 355, 373, 421,
   433, 445, 487, 493]

/-- At position `i` compare the renamed word with reference site `u*i mod 546`.
The caller restricts `u` to units. -/
def Matches (w : ℕ → Fin 6) (u : ℕ) (π : Equiv.Perm (Fin 6)) : Prop :=
  ∀ i c : ℕ, 1 ≤ i → i ≤ 545 → mask[u * i % 546 - 1]? = some c → c < 6 → (π (w i)).val = c

end ClassicalSchur.Locked545.SingleMask
