# Projection at the forced split lower bound

This pilot uses fixed terminal sets from the [large-branch witness bank](large-branch-witnesses546.json). Each set is maximal sum-free and contains 546. Its five-colour complement problem is still open in the runs below.

## Identifying equal colours

**PROVEN (independently checked hand argument).** Fix a sum-free set T ⊆ [1, 546] containing 546 and give it the terminal colour. Put x and 546 − x in the same class of variables whenever both are outside T and their colours are required to agree. Keep the endpoints separate at every prescribed split outside T, and require unequal colours there. Site 273 contributes one variable. For each ordinary sum a + b = c whose sites are outside T, forbid a single colour on all its variables. A sum may involve only two variables after identification, including when a = b.

Every proper word with this terminal set and prescribed split set gives a satisfying assignment. In the other direction, lift the assignment to the complement of T and use the terminal colour on T. A monochromatic sum there is excluded by sum-freeness of T. A monochromatic sum in any other colour would violate a projected constraint. The equalities and inequalities give exactly the prescribed splits.

Each member of T other than 546 forces its own split, since 273 is absent and T cannot contain two complementary endpoints. The ordinary double 182 + 182 = 364 also forces a split. At the resulting lower bound, the only split outside T is at 182 if T contains neither centre site. If T contains one, every split meets T. There are 272 complementary pairs and the midpoint, giving 273 variables plus one for the additional split if present. The reduction needs neither `NoFive` nor membership in a locked family. It uses a fixed split set and does not impose the ordering condition of `Normal`. See the [centre-site bound](../../lean/ClassicalSchur/TerminalCenter546.lean).

## Pilot

**EMPIRICALLY VERIFIED.** The [checker](check-minimum-split-projection.py) matches direct enumeration on 256 small terminal and split specifications, yielding 236 lifted colourings. The SAT and UNSAT controls also pass. The ordered UNSAT control's trace was independently replayed with `cake_lpr`. On the six selected witnesses the results are as follows.

| Terminal sites | Forced splits | Colour variables | Distinct bans after removing ternary supersets of binary bans | CaDiCaL |
|---:|---:|---:|---:|:---|
| 33 | 33 | 274 | 24,383 | UNKNOWN |
| 38 | 37 | 273 | 24,007 | UNKNOWN |
| 67 | 66 | 273 | 23,683 | UNKNOWN |
| 113 | 112 | 273 | 22,663 | UNKNOWN |
| 116 | 116 | 274 | 22,621 | UNKNOWN |
| 205 | 204 | 273 | 18,474 | UNKNOWN |

A 35-second run without colour ordering and a 65-second run with first-occurrence colour ordering both returned UNKNOWN on every row. These are outcomes of bounded runs. In the first scan, the unsimplified CNFs included ternary supersets of binary bans. Removing those supersets preserves the set of assignments. Run the simplified versions with

```sh
uv run --offline --no-project --no-cache python -B research/obstruction-closure-matrix/check-minimum-split-projection.py --seconds 35 33 38 67 113 116 205
uv run --offline --no-project --no-cache python -B research/obstruction-closure-matrix/check-minimum-split-projection.py --precedence --seconds 65 33 38 67 113 116 205
```

**EMPIRICALLY VERIFIED.** After removing ternary supersets of binary bans, the least variable degree ranges from 133 to 136 in these quotients. Applying the locked-family projector directly to any first hidden variable would enumerate at least 133⁵ choices of one incident ban per colour before checking consistency or removing redundancies. This counts intermediate choices in that projector, not the number of clauses necessary to represent the projection.

**HEURISTIC.** A way to reuse the existing projection checker is to select a smaller subproblem common to a family of `Large` candidates. Use only sites that are outside the terminal set throughout that family and identifications forced by its split restrictions. Every candidate gives a colouring of the resulting constraints. A checked refutation there would exclude the whole family of candidates defining the shared constraints.
