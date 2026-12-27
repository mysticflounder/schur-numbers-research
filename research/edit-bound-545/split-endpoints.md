# How much do split pairs determine about modular sums?

For a proper colouring of 1 through 545, let S be the labels 1 ≤ p ≤ 272
where p and 546 − p have different colours. Put s = |S| and T(s) = s(s + 1)/2.
Let B count pairs x ≤ y with x + y > 546 where x, y and x + y − 546 have the
same colour. Doubles count once.

A **split record** lists each p in S and the two colours at p and 546 − p,
in that order. Two records agree if one global colour permutation identifies
them at the same labels.

## Six colours in the 23 known patterns

**PROVEN (Lean).** Across all proper completions of the
[23 locked patterns](modular-families.md), the split record determines
the pattern. For two words with the same record, at most **six** modular
sums can occur in the first word and be absent in the second. Reversing
the comparison gives |B₁ − B₂| ≤ 6. The bound is attained.

The [family recognition proof](../../lean/ClassicalSchur/SplitFamily545.lean)
allows one global colour permutation. The [directed bound](../../lean/ClassicalSchur/SplitLoss545.lean)
and [sharp example](../../lean/ClassicalSchur/SplitVariation545.lean) use the
same definition of a split record. No claim of completeness of the 23
patterns is needed.

| Information held fixed | Variation in B |
|---|---|
| Only s | **EMPIRICALLY VERIFIED.** At every s from 31 through 42, every B from 2 through 56 occurs. |
| The set S | **PROVEN (Lean).** Two words with the same 20 split labels give B = 6 and 31. |
| The full split record | **PROVEN (Lean).** At s = 8 one record gives B = 7 through 13. The difference 6 is maximal over all s. |

The [witnesses](split-endpoints.tsv) use the pattern colours numbered
1 through 6. The examples with 20 split labels are in patterns 1 and 2.
The difference 25 gives a lower bound on the largest variation for fixed S.

The pattern 9 example has split labels 28, 33, 36, 102, 103, 142, 182 and
233. Start at B = 7 and independently change **both sites** of any of the
following matched pairs. All 64 choices are proper. Each change adds one
sum and preserves the original seven.

| Label | New colour | New sum modulo 546 |
|---:|---:|---|
| 61 | 3 | 513 + 518 → 485 |
| 79 | 5 | 182 + 443 → 79 |
| 139 | 5 | 443 + 510 → 407 |
| 175 | 3 | 404 + 513 → 371 |
| 205 | 5 | 443 + 444 → 341 |
| 210 | 5 | 313 + 443 → 210 |

The [switch proof](../../lean/ClassicalSchur/SplitEndpointExamplesSwitches.lean)
checks the exact set of sums for every choice. The two 20-label words and
the two extreme eight-label words are checked in the
[example module](../../lean/ClassicalSchur/SplitEndpointExamples.lean).

**EMPIRICALLY VERIFIED.** The [joint counts](modular-families.md#counts-and-scope) give 2,356
distinct (s, B) pairs. At each s the attainable B values fill the interval
from their minimum to their maximum, with one exception. At s = 58 they
are 23, 24 and 26 through 52. Only s = 2 and 3 attain T(s) − 1.
At s = 4, 5 and 6 the maxima are 8, 12 and 15. Which records and counts
occur outside the 23 patterns remains open.

### Checking the bound of six

The [Lean proof](../../lean/ClassicalSchur/SplitLossBins.lean) assigns each
possible loss to one of at most six groups per pattern. A candidate records
the summands, their colour in each word and the new output colour. If the
output were split, the permutation would preserve its colour agreement
with the summands. Thus the output and its reflection match in both words.
This fixes four sites in each word, allowing repetitions.

Lean checks [the groups](../../lean/ClassicalSchur/SplitLossData.lean)
against the catalogue’s complete list of possible sums. For two distinct
pairs in one group, the forced colours would disagree at a site, violate
an ordinary sum constraint, or fail a required colour comparison under
the permutation. These comparisons use sites 182 and 364 as well as the
summands and their reflections. Each group therefore accounts for at most
one distinct lost pair.

### Independent Python check

Use the ordinary sum constraints of the [family model](modular_families.py).
For each label test which ordered pairs of different colours extend to a
proper completion and whether the two sites can match.

1. For each pair of patterns test the 720 colour permutations at every
   label forced to split in either pattern. Only pattern 4 paired with
   5 or 19 survives. In each case require pattern 4 to match at every
   label where the other pattern always matches. Neither constrained
   pattern 4 has a completion.
2. Within one pattern consider every permutation π compatible with the
   forced splits. If a sum x + y → z of colour c disappears, x and y
   must still have colour π(c) in the second word, since both are split
   endpoints. The result z must belong to a matched pair in both words.
   Otherwise π would carry its colour along too. At the midpoint the
   matched pair is a single site.
3. For each such candidate force x, y, z and 546 − z to colour c in the
   first word. In the second force x and y to π(c), and z and 546 − z
   to a common colour different from π(c). Search all selections of
   seven distinct summand pairs, pruning whenever either set of forced
   colours has no proper completion. Every branch fails. Allowing the
   two completions to disagree elsewhere covers every actual loss of
   seven sums with the same record.

## A bound for arbitrary proper words

**PROVEN (Lean).** The [bound](../../lean/ClassicalSchur/ModularHighCount545.lean)
applies to any finite palette at modulus 546. The subtraction of one uses
546 = 3 × 182. Write h(p) = c(546 − p) and ℓ(p) = c(p).
Let nᵢ count the high endpoints of colour i among splits and let j be
any colour with largest count m. Then

> B ≤ T(s) − 1 − ∑ nᵢ nₖ,

where the sum is over i < k with i ≠ j and k ≠ j. In particular,
attaining T(s) − 1 requires at most two high colours among the splits.

The [split argument](modular-counterexamples.md#why-a-violation-needs-at-least-four-splits)
uses only properness. Both summands come from split pairs. For p < q
the summand from p must be 546 − p to wrap. At most one endpoint of q
has colour h(p). The double at p = 182 is impossible since 182 + 182 = 364
forces different colours. Thus there are at most s − 1 doubles,
∑ᵢ nᵢ(nᵢ − 1)/2 cross-pairs with equal high colours, and at most

> D = ∑ over q in S of |{p in S with p < q and h(p) = ℓ(q)}|

cross-pairs with different high colours. Using D directly retains the
order information. When the colours at 546 − 2p are known, replace
s − 1 by the exact number of p in S with c(546 − 2p) = h(p).

To bound D from the counts, scan the labels in increasing order.
After t labels let u be the largest high-colour count, initially zero.
If u stays fixed at the next step, the quantity u(t − u) grows by u,
at least the number of previous high endpoints matching the new low
colour. If u grows by one, that quantity grows by t − u. The new high
colour already occupied u sites, and none can match the new low colour.
Thus D ≤ m(s − m). Substitution gives the displayed bound.

## What one extra colour permits at the same modulus

**EMPIRICALLY VERIFIED.** Take [line 929](../all-545-words-2.txt#L929),
set site 327 to colour 2 and site 364 to colour 7. Direct enumeration
checks that this word is proper, its only split is 182, and 364 is its
only site of colour 7.

**PROVEN (Lean).** Lean verifies the [packed base word](../../lean/ClassicalSchur/SevenSplitBase.lean)
and the [exact range](../../lean/ClassicalSchur/SevenSplitTheorem.lean).
With seven colours,
for every 1 ≤ s ≤ 37 there is a single split record allowing every count
from 0 through T(s) − 1. At s = 37 this gives all 703 values from 0
through 702.

Let k = s − 1 and take X = [146 − k, 145], empty for k = 0. Give
546 − p colour 7 for each p in X. Independently choose any labels from
219 through 273 and paint both endpoints of each chosen pair 7, counting
the midpoint once. All 7s lie in [219,436], which is sum-free since
219 + 219 > 436. The other colour classes only shrink. The splits are
exactly X ∪ {182}, with all their high endpoints coloured 7.

For each unordered p, q from these split labels except the double 182,
the only possible summands are their high endpoints. The target is
546 − p − q in [219,327]. So this sum occurs precisely when the label
r = min(p + q, 546 − p − q) is chosen. Give r weight equal to its
number of candidate sums. The possible B values are the subset sums of
these weights.

Process labels in order. At each of the first k labels, 219 through
218 + k, there is one contribution from 182 paired with a member of X.
There are at most r − 219 other contributions, since elements of X are
at least 110 and their sum is at most 290 < 546 − r in this range.
Thus each weight is at most one plus the sum of the preceding weights.
Later labels have at most two possible sums of members of X, each with
at most ⌈k/2⌉ unordered representations. Their weight is at most k + 1,
and the first k labels already contribute at least k. A new weight w
added to a filled interval [0,N] fills [0,N+w] whenever w ≤ N + 1.
This proves the claim since the weights total T(s) − 1.

## Replay

The [Lean audit](../../lean/ClassicalSchur/SplitRecord545AxiomAudit.lean)
is imported by `SchurProofLibrary`. Its build target from `lean/` is
`ClassicalSchur.SplitRecord545AxiomAudit`. It needs no external census data.

The [checker](split_endpoints.py) uses the Python standard library.
The first command checks the endpoint comparisons, witnesses and
seven-colour construction. The [partition generator](emit_split_loss.py)
reconstructs the Lean certificate from the checked colour domains and
candidate rows. The last two commands regenerate the six-colour counts
and print the full table by s.

```sh
uv run --offline --no-project --no-cache python -B research/edit-bound-545/split_endpoints.py
uv run --offline --no-project --no-cache python -B research/edit-bound-545/emit_split_loss.py --check
uv run --offline --no-project --no-cache python -B research/edit-bound-545/modular_families.py --details scratch/modular-counts
uv run --offline --no-project --no-cache python -B research/edit-bound-545/split_endpoints.py --counts scratch/modular-counts
```
