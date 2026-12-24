# Four split pairs can give eight modular sums

Let c be a proper colouring of 1 through 545. No x, y and x + y in that
interval have the same colour, including when x = y. Write s for the
number of p in 1 through 272 with c(p) ≠ c(546 − p). Call p the
representative of that split pair.

Count one modular sum for each 1 ≤ x ≤ y ≤ 545 such that z = (x + y) mod 546
is nonzero and c(x) = c(y) = c(z). Write b for this count.

## Counterexamples within the known patterns

**EMPIRICALLY VERIFIED.** The [eleven words](modular-counterexamples.tsv)
are proper six-colourings with b > 2s − 1. Each meets the fixed sites of
its [listed pattern](../../lean/ClassicalSchur/LockedData545.lean).
Pattern 1 gives 31 sums at s = 12, eight above the proposed bound.
Patterns 5 and 10 each give eight sums at s = 4.

In the pattern 5 word the split representatives are 18, 61, 182 and 191.
Every two distinct representatives contribute a sum. Two more sums come
from doubles. The table gives all eight, with x + y = 546 + z.

| Representatives | x | y | z |
|---|---:|---:|---:|
| 18, 61 | 485 | 528 | 467 |
| 18, 182 | 182 | 528 | 164 |
| 18, 191 | 355 | 528 | 337 |
| 61, 182 | 182 | 485 | 121 |
| 61, 191 | 355 | 485 | 294 |
| 182, 191 | 191 | 364 | 9 |
| 61, 61 | 485 | 485 | 424 |
| 191, 191 | 355 | 355 | 164 |

Two single-site edits show how the count changes. Each starts from the
pattern 5 word and preserves properness and all fixed sites.

* Change site 528 from 2 to 1. This removes the split at 18 and exactly
  the three sums involving 528. The resulting word attains b = 2s − 1 = 5.
  Reversing the edit adds three sums while the proposed bound grows by two.
* Change site 485 from 2 to 5. This removes exactly the four sums involving
  485. The same four split pairs thus support either four or eight sums,
  depending on the colours of their endpoints.

## Why a violation needs at least four splits

**PROVEN (Lean).** Every proper six-colouring of 1 through 545 satisfies
s ≥ 1 and b ≤ s(s + 1)/2 − 1. The
[general bound](../../lean/ClassicalSchur/ModularSplitBound545.lean) also
proves that a violation of b ≤ 2s − 1 requires at least four splits.

Each modular sum must wrap by properness. Since (546 − x) + z = y,
the colour of 546 − x differs from that of x. The same argument applies
to y. Thus both summands belong to split pairs, ruling out the midpoint 273.

Group sums by their two split representatives p ≤ q, allowing repetition.
For p < q, the summand from the first pair must be 546 − p, since even
p + (546 − q) falls below 546. At most one of q and 546 − q shares its
colour. For p = q, only the double of 546 − p can wrap. This gives at
most one sum per choice of representatives.

The ordinary sum 182 + 182 = 364 forces 182 and 364 to differ in colour.
So 182 always represents a split pair, and its double 364 + 364 wraps to
182 and cannot contribute. This removes one of the s(s + 1)/2 choices.
At s = 1, 2 and 3 the resulting bounds are 0, 2 and 5, respectively,
all at most 2s − 1.

## What can vary with the same four splits?

**PROVEN (Lean).** In a proper completion of pattern 5 with exactly
the split representatives 18, 61, 182 and 191, five colour tests determine
the entire set of modular sums. The
[universal formula](../../lean/ClassicalSchur/ModularPatternFive545Universal.lean)
also proves that there are exactly 14 attainable sets. In the TSV labels,
let a, d, u, v and t indicate colour 2 at sites 528, 485, 121, 294 and 467
respectively. Then

> b = 2 + 2a + d(1 + u + v) + adt.

The two permanent sums are 191 + 364 → 9 and 355 + 355 → 164.
The term 2a gives the two sums of 528 with 182 and 355. The terms d, du
and dv give the double of 485 and its sums with 182 and 355 respectively.
The last term gives 485 + 528 → 467.

To check exhaustiveness, use the split argument above. The eight endpoints
give 16 unordered pairs with sum above 546. Five have conflicting fixed
colours among the summands and result, namely (191,528), (355,364),
(364,364), (364,485) and (364,528). The following ordinary sums exclude
more colours, since both other sites are pinned to the indicated colour.

| Site | Excluded colour | Ordinary sum |
|---|---|---|
| 528 | 5 | 10 + 518 = 528 |
| 528 | 6 | 58 + 470 = 528 |
| 485 | 1 | 22 + 485 = 507 |
| 485 | 3 | 274 + 211 = 485 |
| 485 | 4 | 362 + 123 = 485 |

Thus (61,528) and (528,528) cannot match their colour-5 results 43 and
510, and (191,485) cannot match its colour-4 result 130. Further, 485
and 528 can only agree in colour 2. Reading the fixed sites of the eight
remaining triples gives the tests above. For (a,d) = (0,0), (1,0), (0,1)
and (1,1), there are at most 1, 1, 4 and 8 sets respectively.

**PROVEN (Lean).** All 14 sets occur. Starting from the pattern 5
word, independently keep or change each of the following groups. Every
site starts in colour 2. Change 528 to 3, 485 to 5, and each of the pairs
(121,425), (294,252), (467,79) together to 3. All 32 choices preserve
properness, the pins and the four splits. Only keeping all five groups
in colour 2 gives eight sums.

The unit counts in the last column are **EMPIRICALLY VERIFIED**.

| Modular sums | Distinct sets of sums | Numbers of units giving a proper image |
|---:|---:|---|
| 2 | 1 | 12 |
| 3 | 1 | 8 |
| 4 | 3 | 5, 8, 12 |
| 5 | 2 | 5, 8 |
| 6 | 3 | 5, 8 |
| 7 | 3 | 5, 8 |
| 8 | 1 | 5 |

**EMPIRICALLY VERIFIED.** For [unit images](unit-images.md), only two tests matter here. There
are 12 successful units when d = 0, eight when d = 1 and u = 0, and five
when d = u = 1. Multiplication by the inverse unit sends every modular
triple to another modular triple. A unit succeeds exactly when every
monochromatic triple still wraps. The checker counts all 144 units for
each choice. An independent check directly tested ordinary sums on all
4,608 images.

## Replay

The search varied the free sites of each pattern and optimised the counts
using CP-SAT. The [checker](check_modular_counterexamples.py) needs only
the public checkout and Python. It checks the pins, enumerates all unordered
summands including doubles, rejects ordinary monochromatic sums, and
compares the counts with the table. The TSV uses colours 1 through 6 in
the order of Lean colours 0 through 5.

```sh
uv run --offline --no-project --no-cache python -B research/edit-bound-545/check_modular_counterexamples.py
```

These witnesses leave open the maximum b at fixed s and the existence of
a proper six-colouring of 1 through 546.
