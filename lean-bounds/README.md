# Schur and multicolour triangle Ramsey bounds

**PROVEN in Lean.** The package gives S(4) = 44 and the upper bounds
below. All the numerical theorems have closed proofs. They need no
unproved Ramsey bound, SAT oracle or external proof file.

The [catalog declarations](SchurBounds/Catalog.lean) use only natural
numbers and finite types. Import `SchurBounds.Catalog` and prefix the names
in the tables with `SchurBounds.`. The statements follow the
[Schur](https://github.com/daniel-munro/leaps-in-bounds/blob/91bd36f55e7c06f3c75fb0de502ef53e8f471a34/formal/LeapsInBounds/Statements/Schur.lean)
and [triangle Ramsey](https://github.com/daniel-munro/leaps-in-bounds/blob/91bd36f55e7c06f3c75fb0de502ef53e8f471a34/formal/LeapsInBounds/Statements/MulticolorRamsey.lean)
definitions used by Leaps in Bounds. The [audit](../docs/skeptic-catalog-bounds-2026-12-31.md)
records the checks against those definitions.

## Schur numbers

The upper bound n forces a monochromatic x + y = z on [1,n + 1].
The summands can be equal. For four colours, `schur_4_lower_44` gives
a [colouring through 44](SchurBounds/SchurFourCompact/Witness.lean).
The [compact proof](SchurBounds/SchurFourCompact.lean) rules out a colouring
through 45 by renaming colours in order of first use and exhausting the
remaining choices in eight Lean modules. The equality in the project's
notation is `ClassicalSchur.schurNumber_four_compact`.

| Colours | Upper bound | Theorem |
| ---: | ---: | --- |
| 4 | 44 | `schur_4_upper_44` |
| 5 | 301 | `schur_5_upper_301` |
| 6 | 1,836 | `schur_6_upper_1836` |
| 7 | 12,853 | `schur_7_upper_12853` |
| 8 | 102,880 | `schur_8_upper_102880` |
| 9 | 925,921 | `schur_9_upper_925921` |
| 10 | 9,259,300 | `schur_10_upper_9259300` |
| 11 | 101,852,301 | `schur_11_upper_101852301` |
| 12 | 1,222,227,744 | `schur_12_upper_1222227744` |
| 13 | 15,888,960,673 | `schur_13_upper_15888960673` |
| 14 | 222,445,449,604 | `schur_14_upper_222445449604` |

## Multicolour triangle Ramsey numbers

Each theorem forces a monochromatic triangle a < b < d in a colouring
of the edges of the complete graph on n vertices. The statement reads
only the edges (a,b), (a,d) and (b,d).

| Colours | Vertices | Theorem |
| ---: | ---: | --- |
| 4 | 62 | `ramsey_4_upper_62` |
| 5 | 307 | `ramsey_5_upper_307` |
| 6 | 1,838 | `ramsey_6_upper_1838` |
| 7 | 12,861 | `ramsey_7_upper_12861` |
| 8 | 102,882 | `ramsey_8_upper_102882` |
| 9 | 925,931 | `ramsey_9_upper_925931` |

The [four-colour proof](SchurBounds/TriangleRamseyFour62.lean) checks the
finite cases for the bound of Fettes, Kramer and Radziszowski. Starting
from r₄ = 62, the recurrence rₖ = k(rₖ₋₁ − 1) + 2 supplies the other
triangle bounds. [Higher.lean](SchurBounds/Higher.lean) continues through
14 colours. For even k the difference colouring gives S(k) ≤ rₖ − 2.
For odd k ≥ 5 the centred interval argument applied to rₖ₋₁ saves
another k − 1. Thus r₄ = 62 gives S(5) ≤ 301 and r₆ = 1,838 gives
S(6) ≤ 1,836. The five-colour result records what this method delivers.
The catalog's S(5) ≤ 160 entry needs a stronger proof.

## Use in the six-colour project

**PROVEN in Lean.** [Applications.lean](SchurBounds/Applications.lean)
supplies all four small Schur bounds used by the
[ten-run argument](../research/obstruction-closure-matrix/ten-run-obstruction.md).
In a proper five-colouring of the [Rule 90 intersection D](../research/rule90-546/intersection.md),
any two distinct colours cover at most 95 of the 103 signed sites.
The specified cap shapes at 546 and 548 cannot both occur in a proper
six-colouring through 548.
The interval shape at 546 cannot persist through 742, and the one at
548 cannot persist through 744.

**CONJECTURED.** S(6) = 545. The bounds here leave open the Lean inputs
S(5) ≤ 160 and R₄(3) ≤ 60, the two split exclusions and the separate
`Large` case. See the [closure matrix](../research/obstruction-closure-matrix/README.md).

## Build and audit

Use a checkout of this repository with both `lean/` and `lean-bounds/`.
The latter has a relative Lake dependency on the former. From the repository
root, with the pinned Lean toolchain installed, run

```sh
cd lean-bounds
lake exe cache get
LEAN_NUM_THREADS=4 lake build
lake env lean SchurBounds.lean
```

The case proofs are resource intensive. Lower the thread count to reduce
peak memory. For just the four-colour Schur proof, build
`SchurBounds.SchurFourCompact`. The normal S(6) build in `lean/` does
not run the separate bounds package.

The default target [SchurBounds.lean](SchurBounds.lean) checks the statement
types and audits every imported theorem in the `SchurBounds` and
`ClassicalSchur` modules. It rejects local axiom declarations and dependencies
outside `propext`, `Classical.choice` and `Quot.sound`. The final command
prints the audit summary again even on a cached build.

To check the 18 catalog declarations directly against a local checkout
of Leaps in Bounds, run this optional command from `lean-bounds/`
after building the package.

```sh
lake env bash check-catalog.sh /path/to/leaps-in-bounds
```

The [comparison](check-catalog.sh) compiles the checkout's two statement
files unchanged against this package's Mathlib and type-checks each
declaration. The catalog checkout is only needed for this step.

## Sources and licence

* The direct proof of the value found by [Golomb and Baumert](https://doi.org/10.1145/321296.321300)
  comes from Adam McKenna's Schur formalization. The
  [source record](../docs/skeptic-catalog-bounds-2026-12-31.md#source-record)
  identifies the imported modules and the two extracts.
* The Clebsch classification, Ramsey certificates and initial upper bounds
  come from the [schur-538 upper-bound package](https://github.com/mysticflounder/schur-538/tree/14666b32e8bf875ec7f49af844b12f3b3ae9e78a/lean-upper-bound).
  They follow [Fettes, Kramer and Radziszowski](https://www.cs.rit.edu/~spr/PUBL/paper43.pdf).
  This package shares the basic Schur definitions with [the main library](../lean/ClassicalSchur/).
* Leaps in Bounds credits Lucas Masbatin with Claude for the
  [conditional odd-colour bounds](https://github.com/daniel-munro/leaps-in-bounds/blob/91bd36f55e7c06f3c75fb0de502ef53e8f471a34/formal/LeapsInBounds/Proofs/SchurFromRamsey.lean).
  The present development supplies the starting bound R₄(3) ≤ 62 in Lean.

These are formalizations of known bounds. AI systems wrote the Lean code
under Adam McKenna's direction. Gemini and Claude contributed to the
Ramsey formalization. The package uses the
[Apache License 2.0](../LICENSE-APACHE).
