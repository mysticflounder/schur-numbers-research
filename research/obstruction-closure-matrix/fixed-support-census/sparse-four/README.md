# Four terminal sites below 546

21 December 2026

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160.** After
[terminal insertions at fixed split support](../sparse/README.md),
a representative with s ≥ 6 splits and exactly four sites below 546
of its terminal colour can have **only 6, 7, 8 or 9 splits**. At 8
or 9 splits, every split label is divisible by 7 or every split label
is divisible by 13. The [remaining list](full.txt) contains 1,075
rows. Its entries satisfy necessary tests. Realizability is open.

In particular, under the same inputs and the preceding three-site
check, s ≥ 10 guarantees a representative with at least five terminal
sites **below** 546. So does s ≥ 8 when the split support lies in
neither grid. Both conclusions preserve all original split labels
and original terminal sites. They concern representatives, with no
ordering of the nonterminal colours.

## Census

**PROVEN by direct argument.** Write A for the four sites below
546 of colour L = c(546). As in the [blocker proof](../sparse/README.md#blockers),
P consists of labels 1 ≤ x ≤ 272 with neither x nor 546−x in A, for
which adding either endpoint individually to A ∪ {546} violates
sum-freeness. At termination each of the s − 4 split pairs lacking L
has label in P. Write D for the set of these labels. Enumerate every
subset D ⊆ P of size at least two, requiring 182 ∈ D unless 182 or
364 belongs to A. Taking all of P as the split labels lacking L would
lose cases. A row of [full.txt](full.txt) is A followed by D, each in
increasing order. The support consists of D and the four folded labels
min(a,546−a) for a ∈ A.

**EMPIRICALLY VERIFIED.** [census.cpp](census.cpp) visits sorted
quadruples using the necessary obstruction at 182. If none of the
first three entries supplies 91, 182, 364 or a pair with sum or
difference 182, the fourth must supply one of them. The program
tests sum-freeness and computes P using sums, differences and halves.
It visits 144,949,460 quadruples and retains 1,164,503 before the
progression tests. See [census.out](census.out).

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160.** The three tests
A ∩ j·[1,161] ≠ ∅ for j = 1, 2, 3 leave 691,458 sets A.
[verify-census.cpp](verify-census.cpp) independently starts at the
other central endpoint, 364. It allows every fourth value and
checks the insertions directly. The sorted A,P files agree byte for
byte. [expand.pl](expand.pl) enumerates 1,016,138 rows A,D.

## Joint pullbacks

**PROVEN by direct argument, conditional on S(5) ≤ 160.** For every
u in [1,272] with gcd(u,546) ≤ 3, each residue ui for i ∈ [1,161]
is nonzero modulo 546. Read a colour other than L from the two sites
at ±ui. For a matched pair use both sites as sources. At a split
with L use the other endpoint. At a label of D choose either endpoint
**independently at each occurrence**.

Each choice has a monochromatic x + y = z. At least two occurrences
among x, y, z must be split, counting a repeated summand twice.
Indeed if at most one is split, the other two sites have the same
colour at either sign. In the relation ux + uy − uz = 0 modulo 546
negate all signs together if necessary to read the split occurrence.
For a non-wrapping sum the representatives give an ordinary violation.
For a wrapping sum a + b = 546 + c, at least one summand is matched.
If a is matched, (546−a) + c = b is an ordinary violation. The case
of b uses (546−b) + c = a. This is the argument of
[MixedPairCore.no_lifted](../../../../lean/ClassicalSchur/MixedPairCore.lean).

Each such sum requires its source sites to share one colour. The set
must be sum-free and cannot contain both ends of a pair of D. Take
the list of possible source sets for each choice of u and endpoints.
A proper word must realize at least one set from each list. Identical
lists need be tested only once. A list containing a shorter retained
list is redundant. Whenever two chosen sets intersect, all sites in
their union must share a colour. Thus test the lists jointly, joining
intersecting sets, rejecting a union that violates either condition.
If a list already contains a set inside one of these components, it
is satisfied. Otherwise branch over all admissible unions for that
list. A work limit always retains the row. Disjoint components may
still have the same colour. This test does not require or construct a
proper assignment of colours to the components.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160.**
[joint.cpp](joint.cpp) tested the complete expanded panel. It forms
sums of two split indices, and also differences of two split indices
when the remaining summand is matched. A direct exclusion means an
empty list. A joint exclusion means the lists admit no compatible
choices. No row reached the 10,000-visit limit.
[Receipt](full.out) · [Support counts](summary.out)

| s | A,D rows | Direct exclusions | Joint exclusions | Retained | Distinct supports | Rows on 7 | Rows on 13 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 874,543 | 867,257 | 6,689 | 597 | 516 | 181 | 268 |
| 7 | 133,035 | 127,487 | 5,154 | 394 | 357 | 125 | 161 |
| 8 | 8,015 | 7,026 | 913 | 76 | 69 | 24 | 52 |
| 9 | 539 | 392 | 139 | 8 | 8 | 1 | 7 |
| 10 | 6 | 3 | 3 | 0 | 0 | 0 | 0 |

The maximum size of P after the progression tests is six, so there
are no larger rows. The last two columns count A,D rows on the two
grids. They are disjoint here.

See the separate [periodic mark certificates](marks/README.md) for
an additional check using R₅(3) ≤ 307. The table above and the full
retained list do not use that bound.

## Replay

Use a scratch copy of this directory on Trixie. GNU C++ 14.2 with
C++20 and standard Perl suffice. The two census programs used about
5 and 9 CPU seconds, expansion 2 seconds and the full joint replay
106 seconds at nice 19 on one core.

```sh
set -eu
for name in census verify-census joint filter
do
    nice -n 19 g++ -O3 -std=c++20 -D_GLIBCXX_ASSERTIONS -Wall -Wextra "$name.cpp" -o "$name"
done
nice -n 19 ./census > panel 2> census.log
cmp census.log census.out
nice -n 19 ./verify-census > independent
cmp panel independent
nice -n 19 perl expand.pl panel > expanded
nice -n 19 ./joint 1 10000 < expanded > retained 2> full.log
cmp retained full.txt
cmp full.log full.out
nice -n 19 perl summary.pl retained > summary.log
cmp summary.log summary.out
```

**EMPIRICALLY VERIFIED, conditional on the same inputs.** As an optional
speed check [filter.cpp](filter.cpp) stores the multipliers supporting
each folded triple in a bit mask. It fixes one endpoint per label of D
in each pullback. A multiplier with a unique feasible triple forces
equality of all its source sites. Repeating the mask test after these
joins leaves [1,460 rows](filter.out). The joint pass on these rows
gives the same final file in about three CPU seconds for both passes.
The full replay above does not use this optimization.

```sh
nice -n 19 ./filter < panel > reduced 2> filter.log
cmp filter.log filter.out
nice -n 19 ./joint 1 10000 < reduced > quick 2> joint.log
cmp joint.log joint.out
cmp quick full.txt
```
