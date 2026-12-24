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

**PROVEN (hand proof).** Every proper colouring of 1 through 545 satisfies
s ≥ 1 and b ≤ s(s + 1)/2 − 1.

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
