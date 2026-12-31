# Math skeptic audit of the Schur and triangle Ramsey bounds

| Field | Record |
| --- | --- |
| Target | [SchurBounds](../lean-bounds/README.md) |
| Date | 2026-12-31 |
| Verdict | CERTIFIED |
| Scope | 18 catalog declarations and the applications to six-colourings |

## Claim ledger

The [table of bounds](../lean-bounds/README.md) gives the exact numerals
and declaration names. Each row below covers a group checked by the
same argument.

| Claim | Evidence | Status |
| --- | --- | --- |
| S(4) = 44 | [Witness](../lean-bounds/SchurBounds/SchurFourCompact/Witness.lean) and [exclusion at 45](../lean-bounds/SchurBounds/SchurFourCompact.lean) | **PROVEN in Lean** |
| R₄(3) ≤ 62 | [Four-colour reduction and case proofs](../lean-bounds/SchurBounds/TriangleRamseyFour62.lean) | **PROVEN in Lean** |
| Triangle bounds for five to nine colours | [Initial steps](../lean-bounds/SchurBounds/TriangleRamseyFour62.lean) and [recurrence](../lean-bounds/SchurBounds/Higher.lean) | **PROVEN in Lean** |
| Schur upper bounds for five to fourteen colours | [Ordinary and centred interval arguments](../lean/ClassicalSchur/SchurBound.lean) applied to the closed Ramsey bounds | **PROVEN in Lean** |
| Small Schur inputs, signed row, cap shapes and interval extensions | [Applications](../lean-bounds/SchurBounds/Applications.lean) | **PROVEN in Lean** |

## Checks for overstated claims

* The 44-site witness has four colours. Direct enumeration of the
  484 unordered positive pairs with sum at most 44 found no monochromatic
  sum, including on the diagonal. The exclusion at 45 first proves that a
  permutation of colours puts any colouring into first-use form. This
  bounds the next colour by one more than the **largest** earlier colour.
  The proof transports properness through the permutation.
* The Ramsey reduction works on arbitrary ordered pairs x < y. It selects
  62 vertices, injects the palette into four colours, and extends the edge
  colouring symmetrically. The [catalog adapter](../lean-bounds/SchurBounds/Catalog.lean)
  returns three strictly ordered vertices without assuming symmetry of
  the caller's function. The certificate checks include the enumeration
  of models and all six groups of refutations.
* The Schur adapter forces a sum through n + 1 for an upper bound n.
  It allows x = y. The four-colour lower bound uses n itself.
  The catalog comparison checks both thresholds and the orientation of
  all equalities against the original definitions. The S(5) ≤ 301
  declaration is an extra consequence. It cannot certify the catalog's
  S(5) ≤ 160 entry.
* The two-colour limit of 95 requires distinct colours and a proper
  five-colouring of the Rule 90 intersection D. The cap incompatibility
  assumes properness through 548 and both specified shapes. The interval
  exclusions use 742 for the shape at 546 and 744 for the shape at 548.

## Checks for understated claims

The catalogue of Schur results includes the equality at four colours.
The four-colour Ramsey proof supplies the starting premise in the
[conditional derivation](https://github.com/daniel-munro/leaps-in-bounds/blob/91bd36f55e7c06f3c75fb0de502ef53e8f471a34/formal/LeapsInBounds/Proofs/SchurFromRamsey.lean).
Independent integer arithmetic checked the recurrence from 62 through
14 colours. The odd-colour saving of k − 1 is measured against the
recurrence estimate rₖ − 2. The actual Ramsey numbers need not attain rₖ.

The [ten-run argument](../research/obstruction-closure-matrix/ten-run-obstruction.md)
is a hand proof with its four numerical inputs now available in Lean.
Existing computational claims retain their evidence labels. The package
does not establish S(5) ≤ 160, R₄(3) ≤ 60 or S(6) ≤ 545 in Lean.
The [closure matrix](../research/obstruction-closure-matrix/README.md)
retains all four blueprint inputs and the separate open case `Large`.

## Replay

The package build passed with Lean v4.37.0. The [axiom audit](../lean-bounds/SchurBounds.lean)
checked 8,981 theorems in 106 bounds modules and 15 shared modules.
No module in that set declared an axiom. The 18 catalog declarations
each used only `propext`, `Classical.choice` and `Quot.sound`.
The comparison against the original statement files passed for
one Schur lower bound, eleven Schur upper bounds and six Ramsey upper bounds.

See the [build instructions](../lean-bounds/README.md#build-and-audit).
The optional [catalog check](../lean-bounds/check-catalog.sh) reads the
two statement files at Leaps in Bounds revision
[`91bd36f`](https://github.com/daniel-munro/leaps-in-bounds/tree/91bd36f55e7c06f3c75fb0de502ef53e8f471a34/formal/LeapsInBounds/Statements).
It uses this package's Lean and Mathlib versions. A successful comparison
checks types and does not register a submission with the catalog.

## Source record

* The 12 compact Schur modules come from Adam McKenna's Schur source
  revision `f2d3f39e32b041338f8a7ba19b7ba5548a17bb98`. Ten retain the
  original proof bodies. `FirstUse` extracts the normalization from
  `ExhaustiveCover` and the earlier-colour lemma from `Horizons`.
  `Witness` extracts the checker and colouring from
  `Windows`. The checker helpers are private to the module.
* The other 91 imported modules come from
  [schur-538, revision `14666b3`](https://github.com/mysticflounder/schur-538/tree/14666b32e8bf875ec7f49af844b12f3b3ae9e78a/lean-upper-bound/ClassicalSchur).
  The port changes module paths, licence references, comments and trailing
  whitespace. Comparison with the source found no changes to proof terms.
* The new `Higher`, `Catalog` and `Applications` modules use the same
  `ClassicalSchur` definitions as the main project. The package root
  contains the statement checks and axiom audit.

To identify the two imported source bundles as published, run the following
from `lean-bounds/` in Bash. Each digest covers the ordered list of file
hashes and relative paths in the public port.

```sh
export LC_ALL=C
shasum -a 256 SchurBounds/SchurFourCompact.lean SchurBounds/SchurFourCompact/*.lean | shasum -a 256
# 6664f523995aff54949efb85029f77bc49388b5a1bc3f39d007363652a7c56e4
shasum -a 256 SchurBounds/Clebsch16.lean SchurBounds/Clebsch16/*.lean \
  SchurBounds/SchurFiveUpperBound.lean SchurBounds/TriangleRamseyFour62.lean \
  SchurBounds/TriangleRamseyFour62/*.lean SchurBounds/TriangleRamseyFour62/Cert*/*.lean \
  | shasum -a 256
# abe146b04631448fb1235be9adb744a9ad9d426ce25019f00ef3dd8ef87ca9c6
```
