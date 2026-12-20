<!-- GENERATED FILE — DO NOT EDIT -->

> **Generated artifact — do not edit.**
> Captured `proof-blueprint spine` output: a point-in-time dump of the
> kernel-mined spine, not authored prose. Hand edits cannot change proof state —
> this file is not an `anchor` input and no gate reads it. For live truth, run
> `proof-blueprint spine`; to refresh the snapshot, re-run the generator
> (`lake-build` rewrites it after every successful build).

spine rooted at: ClassicalSchur.schurNumber_six
(this is a [publish] target_symbol — the claim being gated)
approved axioms: core
open: 6/2217 node(s)
spine source: 31931 line(s) of lean across 2217 decl(s)

open obligations (4):
  💧 ClassicalSchur.BlueprintS6.noFive  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_exactlyFive  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_sixTo272  [sorry]
  💧 ClassicalSchur.BlueprintS6.ramseyFour60  [sorry]
  ❌ Total sorryAx == 4

(open branches only — closed subtrees collapsed; --full for everything)
└── ClassicalSchur.schurNumber_six  ⚓ 01a28745 — Current assembled equality has four open inputs: NoFive, RamseyFour60 and the exactlyFive and sixTo272 row exclusions. The Ramsey-free two-row theorem is conditional on NoFive and both row exclusions.
    ├── ClassicalSchur.BlueprintS6.noFive  [💧]
    │   ├── sorryAx  [💧 sorry]
    │   └── ✓ 1 closed dep(s)
    ├── ClassicalSchur.BlueprintS6.ramseyFour60  [💧]
    │   ├── sorryAx  [💧 sorry]
    │   └── ✓ 1 closed dep(s)
    ├── ClassicalSchur.BlueprintS6.remainingRows
    │   ├── ClassicalSchur.BlueprintS6.no_exactlyFive  [💧]
    │   │   ├── sorryAx  [💧 sorry]
    │   │   └── ✓ 5 closed dep(s)
    │   ├── ClassicalSchur.BlueprintS6.no_sixTo272  [💧]
    │   │   ├── sorryAx  [💧 sorry]
    │   │   └── ✓ 5 closed dep(s)
    │   └── ✓ 6 closed dep(s)
    └── ✓ 2 closed dep(s)

❌ NOT kernel-complete — spine of `ClassicalSchur.schurNumber_six` has:
  - reaches sorry via 4 symbol(s)
  - unapproved axiom on spine: sorryAx (Total sorryAx == 4)

unimported files (2 file(s), 34 symbol(s), 4 sorry — never reached by any lake import chain) — --full to list

comparator packages exempt from the off-spine checks: 29 declaration(s), 13 sorry, in 2 file(s) (the challenge and solution modules of comparator/six/config.json)

name collisions: 13 fully-qualified name(s) declared in ≥2 files
⚠  off-spine / identical-copy collisions (13):
  ⚠ SchurSixClaims.BlueprintS6.exists_schurColoring545  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.BlueprintS6.five_le_mixedLabels_of_noFive  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.ObstructionClosure546.unique_row  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.noFive_iff_schurNumber_le  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_lower  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_bounds  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_five_rows  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_obligations  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_rows  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_rows_noFive  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_seven_rows  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_two_rows  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
