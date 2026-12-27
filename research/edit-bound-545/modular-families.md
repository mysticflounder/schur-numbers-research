# Modular sums across all 23 locked families

The results here cover every proper completion of a
[listed pattern](../../lean/ClassicalSchur/LockedData545.lean), with colours
renamed to match its pins. The classification of proper 545-words outside
those patterns remains open.

Write s for the number of split pairs and b for the number of unordered
monochromatic modular sums, including doubles, as in the
[four-split example](modular-counterexamples.md).

## What determines the sums?

**PROVEN (Lean).** Between 28 and 55 sites per family determine the entire
set of sums. The [catalogue theorems](../../lean/ClassicalSchur/ModularFamilies545.lean)
prove the sum formula and characterize exactly which input assignments extend.

**EMPIRICALLY VERIFIED.** Each site is necessary if the inputs are fixed site
colours. For each such site
there are two proper completions differing only there with different sets
of sums. This does not bound the cost of an adaptive query strategy.

The [catalogue](modular-families.json) uses sites 1 through 545 and colours
1 through 6, in the order of Lean colours 0 through 5. To generate all
possible sum sets for one pattern, use these fields.

1. Pick one colour per site in `domains`.
2. Reject any choice containing a whole row of `forbid`. Each row lists
   two or three [site, colour] pairs. Every surviving choice extends to
   a proper word. Different choices can give the same sum set.
3. For each `sums` row [x, y, z, c, sites], include x + y → z when every
   listed site has colour c. An empty list always succeeds. Each successful
   row contributes one to b. Rows for the same triple in different colours
   are mutually exclusive.

For example, in pattern 5 the sum 191 + 364 → 9 always occurs.
355 + 485 → 294 needs colour 2 at 294 and 485. The sum 485 + 528 → 467
needs colour 2 at all three sites. Sites 29 and 63 cannot both be 2.
The [five tests](modular-counterexamples.md#what-can-vary-with-the-same-four-splits)
apply after specifying four particular split pairs. Allowing the splits to
vary increases the required input to 40 sites in this family.

**EMPIRICALLY VERIFIED.** Of 880 inputs across the families,
315 appear in no projected restriction, so their choice can be made
independently if hidden sites may adjust. The 228 entries in
`interchangeable` allow any of their listed colours with **every other
site held fixed** in any proper completion. Every family retains at least
one restriction between inputs.

## Two sums that survive variation

**PROVEN (Lean).** For each completion, exactly one of the following tests succeeds across
183 ≤ P ≤ 272 and the two specified alternatives. All arrows reduce the sum
modulo 546. Each arrow separately requires a monochromatic triple.

- A plain P requires P + 364 → P − 182 and the double
  (546 − P) + (546 − P) → 546 − 2P.
- P/J keeps that double and instead requires P + (546 − J) → P − J
  and J + 364 → J − 182. The two alternatives are 269/196 and 257/238.

Thus every completion has a double and a sum using 364. In 21 families
the two plain sums are pinned.
The [route table and its classification theorem](../../lean/ClassicalSchur/ModularRoutes545.lean)
show that every completion has a route listed in its pattern's row.
The [route witnesses](../../lean/ClassicalSchur/ModularRouteWitnesses545.lean)
prove that each listed route occurs and that pattern 4 has no single
sum common to all completions.

**EMPIRICALLY VERIFIED.** Pattern 3 has only the double common to all
completions. The case splits below use the attainable colours in the catalogue.

- In pattern 3, site 269 takes 5 or 2. Colour 5 gives the plain 269
  test. Colour 2 forces 196 to be 5 by 73 + 196 = 269, giving 269/196.
- In pattern 4, colour 5 at 364 forces 279 to be 1, giving 267.
  Colour 4 at 364 forces 308 to be 5 and hence 289 to be 2. Then
  colour 4 at 257 gives 257, while colour 5 forces 238 to be 4,
  giving 257/238.

## Family table

Inputs count the sites needed to determine the sum set. Free counts
inputs absent from all projected restrictions. Bans count those
restrictions. Possible counts distinct triples realizable individually.
The last two columns give separate maxima, which can occur in different words.

| Pattern | Tests | Inputs | Free | Bans | Possible | Max b | Max (b − 2s) |
|---|---|---|---|---|---|---|---|
| 1 | 183 | 52 | 16 | 44 | 84 | 56 | 7 |
| 2 | 215 | 45 | 18 | 32 | 73 | 54 | 5 |
| 3 | 269, 269/196 | 55 | 13 | 49 | 72 | 52 | 3 |
| 4 | 257, 257/238, 267 | 52 | 9 | 65 | 68 | 40 | 1 |
| 5 | 191 | 40 | 20 | 20 | 54 | 42 | 0 |
| 6 | 239 | 35 | 13 | 24 | 44 | 33 | -1 |
| 7 | 263 | 41 | 11 | 29 | 54 | 35 | -1 |
| 8 | 197 | 37 | 17 | 12 | 56 | 44 | 1 |
| 9 | 233 | 44 | 14 | 29 | 60 | 47 | 2 |
| 10 | 209 | 37 | 16 | 15 | 45 | 35 | 0 |
| 11 | 225 | 32 | 16 | 13 | 36 | 26 | -1 |
| 12 | 243 | 34 | 17 | 13 | 42 | 33 | -2 |
| 13 | 251 | 43 | 15 | 25 | 57 | 42 | 3 |
| 14 | 227 | 29 | 14 | 12 | 36 | 27 | -2 |
| 15 | 219 | 33 | 11 | 19 | 35 | 24 | -2 |
| 16 | 249 | 35 | 18 | 14 | 38 | 29 | -1 |
| 17 | 207 | 38 | 13 | 24 | 53 | 36 | 2 |
| 18 | 237 | 28 | 10 | 11 | 31 | 23 | -1 |
| 19 | 201 | 36 | 12 | 22 | 44 | 30 | 0 |
| 20 | 185 | 28 | 10 | 16 | 35 | 25 | -2 |
| 21 | 255 | 38 | 16 | 23 | 47 | 26 | -1 |
| 22 | 213 | 37 | 12 | 23 | 40 | 31 | -1 |
| 23 | 261 | 31 | 4 | 25 | 28 | 16 | -2 |

## Counts and scope

The [split endpoint comparison](split-endpoints.md) examines what can
change when the split labels and their endpoint colours are fixed.

**EMPIRICALLY VERIFIED.** The counts, extrema, and unit spectra below come
from exact finite computations.

Among 712,826,054,562,792,178,056,737,849,344 completions,
790,372,540,219,392 satisfy b ≥ 2s. This is about one in 902 trillion
when each completion has equal weight. It does not describe how a search
samples words. At s = 4 alone, 724,775,731,200 of 325,053,189,512,495,104
violate the proposed bound, about one in 448,490.

The largest b is 56 and the largest s is 59. The largest ratio b/s is
31/12. The largest s admitting a violation is 25. Thus the bound
b ≤ 2s − 1 holds throughout these families for s ≥ 26. The largest
excess b − 2s is 7, so b ≤ 2s + 7 throughout, with equality in pattern 1.

For [proper unit images](unit-images.md), every pattern attains each
count from 1 to 9 and also 12. Exactly patterns 2, 3, 5, 6, 7, 8, 10,
13, 14 and 20 attain 10. None attains 11. There are 3,634 pairs of
a pattern and a realizable set of units.

## How to check the calculation

Run from the repository root with Python 3.10 or newer.

```sh
uv run --offline --no-project --no-cache python -B research/edit-bound-545/modular_families.py
```

The [checker](modular_families.py) regenerates the catalogue and compares
it byte for byte. Add `--details scratch/modular-counts` to write counts by
(s, b) and by set of successful units for each pattern. The `--write`
option replaces the catalogue. Counts in the JSON require exact integers.

The [Lean certificate generator](emit_modular_lean.py) uses the catalogue
to emit 23 modules. To compare the generated source with the repository, run

```sh
uv run --offline --no-project --no-cache python -B research/edit-bound-545/emit_modular_lean.py --check
```

The `ClassicalSchur.ModularFamilies545AxiomAudit` Lake target checks the
certificates, including the elimination steps for sites outside the inputs,
and reports the theorem dependencies on axioms.

- For pinned sites of colour c, exclude c at their sums and positive
  differences and at the integer halves of even pinned sites.
  Enumerate all 1 ≤ x ≤ y ≤ 545.
  Skip x + y = 546. Each possible monochromatic ordinary triple forbids
  a simultaneous assignment. Each wrapping triple contributes a test.
- Check possible colours and tests by propagation and exhaustive branching.
  To remove a hidden site, choose one restriction blocking each of its
  colours. Forbid the union of the other assignments in those restrictions.
  Discard inconsistent unions. This rejects precisely the choices with no
  colour left at the hidden site. Repeat until only the inputs remain.
- For necessity, find one proper assignment activating a sum that uses
  the site, subject to the extra restrictions needed for an alternate
  colour there. The second assignment destroys that sum. For the P tests,
  enumerate all assignments to the sites used by those tests and check
  which ones extend.
- Count on the original domains, so every completion has weight one.
  Branch on a site colour, propagate forced choices and multiply counts
  over independent components. For each word count matching mirror pairs
  and wrapping sums. Subtract the matching count from 272 to obtain s.
  In a separate run, combine sets of failing units by union. For the
  image v(i) = w(ui mod 546), a modular sum fails when multiplying its
  summands by the inverse unit gives residues whose sum falls below 546.

Both counts match the [existing completion totals](../independent-site-family/packing3072/locked-check.out)
for every pattern. An independent variable elimination calculation matched
every coefficient of the distribution of b − 2s. Separate searches checked
the individual sums, the single-site changes and all 3,634 sets of units
with their source patterns. The catalogue also reproduced the modular
sums on all 149,175 words in the two public lists by comparison with
direct enumeration over split endpoints. The counting and single-site
necessity computations remain empirical.
