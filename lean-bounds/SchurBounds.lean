/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import SchurBounds.Applications
import Lean.Util.CollectAxioms

/-!
# Publication checks

Pin the numerical claims for both families using only Mathlib types.
Check every imported theorem from this package and the shared Schur library,
including the individual cases used to prove the Ramsey and four-colour bounds.
-/

open ClassicalSchur SchurBounds

private def schurUpper (k n : ℕ) : Prop :=
  ∀ c : ℕ → Fin k, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ n + 1 ∧
    c x = c y ∧ c (x + y) = c x

private def ramseyUpper (k n : ℕ) : Prop :=
  ∀ c : Fin n → Fin n → Fin k,
    ∃ a b d : Fin n, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d

example : schurNumber 4 = 44 := schurNumber_four_compact
example : schurNumber 5 ≤ 301 := schurNumber_five_le_301

example : ∃ c : ℕ → Fin 4, ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 44 ∧
    c x = c y ∧ c (x + y) = c x := schur_4_lower_44
example : schurUpper 4 44 := schur_4_upper_44
example : schurUpper 5 301 := schur_5_upper_301
example : schurUpper 6 1836 := schur_6_upper_1836
example : schurUpper 7 12853 := schur_7_upper_12853
example : schurUpper 8 102880 := schur_8_upper_102880
example : schurUpper 9 925921 := schur_9_upper_925921
example : schurUpper 10 9259300 := schur_10_upper_9259300
example : schurUpper 11 101852301 := schur_11_upper_101852301
example : schurUpper 12 1222227744 := schur_12_upper_1222227744
example : schurUpper 13 15888960673 := schur_13_upper_15888960673
example : schurUpper 14 222445449604 := schur_14_upper_222445449604

example : ramseyUpper 4 62 := ramsey_4_upper_62
example : ramseyUpper 5 307 := ramsey_5_upper_307
example : ramseyUpper 6 1838 := ramsey_6_upper_1838
example : ramseyUpper 7 12861 := ramsey_7_upper_12861
example : ramseyUpper 8 102882 := ramsey_8_upper_102882
example : ramseyUpper 9 925931 := ramsey_9_upper_925931

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let moduleNames := env.header.moduleNames
  let bounds := (moduleNames.filter (`SchurBounds).isPrefixOf).size
  let shared := (moduleNames.filter (`ClassicalSchur).isPrefixOf).size
  let mut theorems : Nat := 0
  for (name, decl) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := moduleNames[idx]!
    unless (`SchurBounds).isPrefixOf mod || (`ClassicalSchur).isPrefixOf mod do continue
    match decl with
    | .axiomInfo _ => throwError "Axiom {name} in {mod}"
    | .thmInfo _ =>
      for ax in (← collectAxioms name) do
        unless allowed.contains ax do throwError "{name} in {mod} depends on {ax}"
      theorems := theorems + 1
    | _ => pure ()
  -- The compact proof has 12 modules, the Ramsey proof 91, and the new
  -- results and interfaces 3. Fail if a source group drops out of the audit.
  unless bounds == 106 && shared ≥ 15 && theorems ≥ 6000 do
    throwError "Unexpected audit scope: {bounds} bounds and {shared} shared modules, {theorems} theorems"
  logInfo m!"Axiom check passed for {theorems} theorems in {bounds} bounds and {shared} shared modules"
