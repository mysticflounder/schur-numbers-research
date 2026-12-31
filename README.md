# Schur Numbers Research

<img src="assets/schurjan.jpg" alt="Meme captioned Schur, Jan" width="250">

This repository contains research materials and Lean formalizations concerning classical Schur colorings. A Schur coloring assigns colors to positive integers without a monochromatic solution to x + y = z, including solutions with x = y.

## Schur and triangle Ramsey bounds

**PROVEN in Lean.** The [bounds package](lean-bounds/README.md) includes
S(4) = 44, S(5) ≤ 301, upper bounds for S(6) through S(14), and multicolour triangle
Ramsey bounds for four through nine colours. It proves R₄(3) ≤ 62 and
derives R₆(3) ≤ 1,838 and S(6) ≤ 1,836. The
[catalog theorems](lean-bounds/SchurBounds/Catalog.lean) use the
statement conventions of Leaps in Bounds.

## One-step extensions

The `ClassicalSchur.OneStepExtension` Lean module provides criteria for extending a proper coloring through `n` to `n + 1` while preserving the existing colors. It describes both directions of the test using complementary pairs, including the midpoint when the new endpoint is even. It also includes specializations for six-color extensions from 545 to 546.

The criteria apply to an individual coloring; they do not by themselves establish a global bound on Schur numbers.

The extension formalization was prompted by Onur Eşer's discussion of extendible Schur colorings and the [counting research note he shared](docs/references/counting-schur-colourings.pdf), especially its prefix conflict-graph construction (page 2). The Lean results give a general one-step criterion; they do not formalize the note's numerical or fixed-prefix claims.

## Restrictions on six-colourings

The [S(6) closure matrix](research/obstruction-closure-matrix/README.md)
lists the cases a hypothetical proper colouring through 546 would have
to satisfy and identifies the remaining proof obligations. Excluding
all proper colourings through 546 remains open.

**PROVEN in Lean.** The [terminal saturation argument](research/obstruction-closure-matrix/terminal-saturation.md)
turns any proper six-colouring through 546 into one with at least 25
sites of the colour of 546 and at least 24 split pairs. This bound
concerns a recoloured representative. The [two-insertion refinement](research/obstruction-closure-matrix/two-insertions.md)
leaves two cases, `Small` and `Large`, and needs no Ramsey or five-colour
input. A [kernel-checked certificate](research/obstruction-closure-matrix/small-certificate/README.md)
excludes `Small`; `Large` remains open.

**CONJECTURED.** S(6) = 545 is the proof-blueprint target
[`ClassicalSchur.schurNumber_six`](lean/ClassicalSchur/BlueprintS6.lean).
The blueprint has four open inputs, the bounds `noFive` and `ramseyFour60`
and the row exclusions `no_exactlyFive` and `no_sixTo272`.

**PROVEN in Lean, conditional on the open exclusion `Large`.** The separate
[`TerminalNoSmall546.schurNumber_six_of_large`](lean/ClassicalSchur/TerminalNoSmall546.lean)
derives the equality from `Large` alone, without the four blueprint
inputs. The live snapshot tracks the configured equality spine and does not
show this separate conditional route.

**PROVEN (Lean), conditional on those inputs.**
[`schurNumber_six_of_obligations`](lean/ClassicalSchur/SixClosure.lean)
combines the nine-row coverage proof with the 545 construction.
The R₄(3) ≤ 60 input is stated as
`BlueprintS6.RamseyFour60` and cites
[Tatarević's repository](https://github.com/milostatarevic/r3333-upper-bound).
Its computational evidence has not been checked in this development. The
blueprint derives the weaker Ramsey inputs from it only for compatibility
with the open signatures of `no_exactlyFive` and `no_sixTo272`.

The [S(6) Comparator checks](lean/comparator/six/README.md) separate the
conditional proof from the unconditional equality. On pushes to main
and pull requests affecting Lean, [CI](.github/workflows/six-comparator.yml)
requires twelve checks covering the lower bound, the unique row, the
five-colour premise, the five-split lower bound and seven conditional equalities.

**PROVEN in Lean, conditional on S(5) ≤ 160.**
[`BlueprintS6.five_le_mixedLabels_of_noFive`](lean/ClassicalSchur/FourSplitClosure.lean)
rules out all seven rows through four splits. Every proper six-colouring
through 546 must have at least five split pairs.

**PROVEN in Lean, conditional on S(5) ≤ 160 and two row exclusions.**
[`schurNumber_six_of_two_rows`](lean/ClassicalSchur/FourSplitClosure.lean)
reduces S(6) = 545 to S(5) ≤ 160 together with the two remaining rows
(`exactlyFive` and `sixTo272`), using no Ramsey premise. The earlier
[`schurNumber_six_of_five_rows`](lean/ClassicalSchur/SevenLastExclusion.lean)
implication remains available. CI reports the unconditional equality as open.
The manual workflow requires full acceptance by default. The separate
[538 Comparator configuration](lean/comparator.json) remains available
for its original Palomar preflight.

The blueprint module is separate from the default library because it contains
open placeholders. Build it explicitly, then initialize the local index and
mine the compiled proof graph:

```sh
cd lean
lake build ClassicalSchur.BlueprintS6
cd ..
proof-blueprint bootstrap
proof-blueprint refs --refresh
proof-blueprint spine --full
```

The blueprint database is local and can be rebuilt from the configuration
and compiled Lean files. The generated
[live blueprint snapshot](docs/live-blueprint.md) records the last rendered
spine, with four open inputs. Run `proof-blueprint spine` for the current graph.

**PROVEN in Lean.** For any completion of one of the 23 patterns in the
[edit bound](research/edit-bound-545/README.md), reaching 546 requires
at least 60 changes on fixed sites, even after relabelling.
[At least one must occur by site 100 and at least five by site 272](research/edit-bound-545/prefix.md).
Among these changes,
[the colour at 546 loses at least 27 fixed sites, a second colour loses
at least 12 and a third loses at least 5](research/edit-bound-545/source-profile.md).
For a proper source, [releasing a palette of colours](research/edit-bound-545/release.md)
reduces to testing the sites left after inclusion-maximal transfers to
frozen colours. The four-colour residual problems remain open.
Every [proper unit image](research/edit-bound-545/unit-images.md) of such a
completion is again a tracked completion up to relabelling. For a
proper tracked word the [possible counts of proper images](research/edit-bound-545/unit-images.md#which-counts-actually-occur)
are 1 through 10 and 12. All images counted are distinct up to colour
renaming. The edit bound note also gives a parity restriction for
arbitrary proper 545-colourings and proves that any universal fixed test
needs at least eight complementary pairs.

**EMPIRICALLY VERIFIED.** For those 23 patterns at least four source
colours must each lose at least four fixed sites. The
[loss-set check](research/edit-bound-545/source-losses.md) gives
the finite tests, the conditional Lean theorem and a formal limit on
the four-colour test.

## Repository contents

- [Local counts](research/local-counts/README.md) and the [reflection restriction](research/reflection-restriction/README.md) describe two further constraints on six-colourings.

- `lean/ClassicalSchur/` contains the extension theorems and their supporting definitions and proofs.
- `research/` contains [545-coloring words](research/all-545-words.txt), [additional words](research/all-545-words-2.txt), the [independent-site family](research/independent-site-family/), [neighborhood examples](research/neighborhood-545/), and a [note on a universal obstruction](research/universal-obstruction/).
- `docs/references/` contains the counting research note and links to Alana Goyal's [studying swarms](https://basecase.vc/notes/studying-swarms) article and its accompanying data.

## Build the Lean development

Install [elan](https://github.com/leanprover/elan), then run from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

The project uses Lean `v4.37.0` and Mathlib pinned at commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The manifest records the full dependency versions. The GitHub Actions workflow builds the development and checks the axioms used by the one-step extension theorems.

The [bounds package](lean-bounds/README.md#build-and-audit) has its own
build and axiom check. Run these separately to verify the larger case proofs.

## License

The files in `lean/ClassicalSchur/` and `lean-bounds/` are available under the [Apache License 2.0](LICENSE-APACHE). See the [bounds package credits](lean-bounds/README.md#sources-and-licence) for provenance. The original repository material is available under [CC BY 4.0](LICENSE). References retain their own applicable terms.
