# Terminal saturation and the upper bound for S(6)

The terminal class consists of all sites with the colour of 546.
A split is a pair x, 546−x with different colours, counted once for
1 ≤ x ≤ 272. A word is proper when every colour class is sum-free,
including the condition on equal summands.

**PROVEN in Lean.** If a proper six-colouring through 546 exists, one
can obtain a proper representative with at least **25 terminal sites
and 24 split pairs**. The bound applies after recolouring. The
[weighted proof](#a-proof-using-cosine-weights) uses neither an S(5)
bound nor a Ramsey bound. The histogram replay below is independent
of this proof.

**PROVEN in Lean, conditional on the ordered exclusion.** In
[`TerminalClosure546`](../../lean/ClassicalSchur/TerminalClosure546.lean),
`schurNumber_six_of_exclusion` combines the checked 545 lower bound with
the exclusion of such ordered representatives. The exclusion remains
open. The [two-insertion argument](two-insertions.md) splits it into
two obligations, an ordered case of size at least 26 and a rigid case
of size 25.

## How to obtain the representative

**PROVEN in Lean.** The following results give the combinatorial part
of the reduction.

- `TerminalSaturation546.proper_put`: the three blocker conditions cover
  all possible new monochromatic triples, including doubled summands.
- `saturate_list`: one pass suffices because blockers remain valid under
  additions to the chosen class.
- `terminal_representative`: the terminal class and all original split
  labels are preserved or enlarged.
- `centre364_anchor`: if neither central site is terminal, saturation
  supplies a smaller terminal anchor a in [1,181] excluding 91, with
  at least one of 364-a and 364+a in the terminal class.
- `terminal_capacity`: if a saturated word has k terminal sites, then
  546 ≤ k(k+1). The sum contribution uses only the k−1 sites of the terminal class other than 546. Gaps and halves use its
  entire population. Thus k≥23.
- `exists_saturated_ge_22`: there is a saturated representative with at
  least 22 splits. The bound concerns the recoloured word. `no_proper_of_saturated_exclusion` makes the reduced
  domain sufficient for the full upper-bound obligation.
- `ordered_representative` and `exists_ordered_saturated_ge_22`: saturate
  the remaining colours in an arbitrary distinct order, without editing
  earlier colours. The terminal sites still force their splits. The theorem
  gives no guarantee for other splits.
- `interval_capacity`: for a saturated word, any target set D inside [1,546] and any bucket
  cover of the terminal class, the cardinality of D is bounded by the interval
  capacities for member sites, halves, unordered sums, positive gaps and
  cross-bucket pairs. Overlapping buckets or duplicate blockers can only
  increase the capacity, so the inequality is necessary.

## A proof using cosine weights

**PROVEN in Lean.** The size-24 census can be omitted.
For t = π/364 let w(x) = 1 − cos(tx) and W = ∑_{x=1}^{546} w(x).
The cosine sum telescopes after multiplication by 2 sin(t/2).
Writing u = t/2 gives

    2 sin(u) ∑_{x=1}^{546} cos(tx) = −cos(u) − sin(u).

Since 0 < sin(u) < 0.0044 and cos(u) > 0.99, the sum of cosines is
less than −103, so W > 649.

For a covering set A of size k containing 546, count the weight of
every site twice. Count members twice, sums and absolute differences
over ordered pairs, and each diagonal sum once more. Distinct pairs
contribute twice in opposite orders. Diagonal sums receive the missing
second copy. All weights are nonnegative, so overlaps are harmless.
For halves, the extra weight per member is at most

    w(⌊x/2⌋) ≤ 1 + w(546+x).

For x ≤ 364 the left side is at most 1. For larger x, the right side is
at least 2 because cos(t(546+x)) = sin(tx) ≤ 0. The sums with 546 lie
outside the interval. The two copies of each therefore pay for both
half contributions beyond the allowance of 1, even for x = 546.
Counting a floor half for an odd x only enlarges the bound.

Write C = ∑_{x∈A} cos(tx). The identity

    w(x+y) + w(|x−y|) = 2 − 2 cos(tx) cos(ty)

gives 2k² − 2C² for all ordered pairs. Members contribute 2k − 2C,
extra diagonals at most 2k, and the halves allowance another 2k.
Completing the square gives

    2W ≤ 2k² + 6k − 2C² − 2C ≤ 2k² + 6k + 1/2.

For k ≤ 24 the right side is at most 1296.5, but 2W > 1298.
This uses the coverage condition alone, without assuming A sum-free.

The steps are formalized in [TerminalWeight546](../../lean/ClassicalSchur/TerminalWeight546.lean),
[TerminalEnergy546](../../lean/ClassicalSchur/TerminalEnergy546.lean)
and [TerminalCos546](../../lean/ClassicalSchur/TerminalCos546.lean).
The last module proves the stronger estimate W > 662 used in the
[two-insertion proof](two-insertions.md).

For a saturated word, each site outside the terminal class has a
blocker in it. This is precisely the coverage condition.
In a proper word, each terminal site x below 546 forces a split with 546−x. The site
273 cannot be terminal since 273+273=546. Distinct terminal sites
give distinct splits, since two complementary terminal sites would
also sum to 546.

`TerminalClosure546.preserving` keeps all the original splits.
`TerminalClosure546.normalized` goes on to order the other five colours
by label. Each site in a later colour then has a blocker in every
earlier colour. Both operations retain all original terminal sites.
Only the first step is used to assert preservation of the original
split support.

## Independent histogram replay

**EMPIRICALLY VERIFIED.** Run the replay from the repository root.

    uv run --no-project python research/obstruction-closure-matrix/check_terminal_capacity.py

The script enumerates count vectors, filters them using interval coverage
inequalities and refines surviving vectors by bisecting each source interval.
The partitions are nested because the endpoints are floors of 545i/m.
The singleton {546} is kept separate. Every tested target mask excludes 546.
The necessary inequality overcounts possible blockers, never undercounts them.

| Terminal size | Regions | Profiles before | After |
|---|---:|---:|---:|
| 23 | 4 | 2300 | 1 |
| 23 | 8 | 360 | 0 |
| 24 | 4 | 2600 | 316 |
| 24 | 8 | 255646 | 37 |
| 24 | 16 | 80292 | 0 |

The [interval proof](../../lean/ClassicalSchur/TerminalIntervalCapacity546.lean)
establishes the capacity inequality, concrete bucket coverage, totals
and refinement identities. The replay checks the finite enumeration
outside Lean. The cosine argument establishes the terminal bound in
Lean without relying on any replay result.

## The anchor at 364

**PROVEN in Lean.** Suppose a proper word through 546 is saturated and
neither 182 nor 364 is terminal. Then `centre364_anchor` supplies
a terminal site a in [1,181] with a ≠ 91 and at least one of 364−a
and 364+a terminal. For a = 91 the first partner would be 273, and
the second would sum with 91 to 546.

There are 180 candidate indices for a. Choosing the least qualifying
index gives disjoint cases under the stated hypotheses. This count
does not show that every case occurs or give a solver runtime estimate.
