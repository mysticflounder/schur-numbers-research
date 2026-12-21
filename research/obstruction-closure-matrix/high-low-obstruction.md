# A high–low coverage obstruction

**PROVEN.** Let B ⊆ {1, …, 546} be sum-free and inclusion-maximal among
sum-free subsets of that interval, with 546 ∈ B. Define

* H = B ∩ [274,545], with h = |H|;
* C = B ∩ [1,272], with m = |C|; and
* ℓ = |C ∩ [1,135]|.

Then

    272 − h ≤ m + h(m + ℓ) + m(m+1)/2 − ℓ(ℓ+1)/2.

The bound uses terminal-set properties alone. It does not assume `NoFive` or
assert that the complement admits a five-colouring.

Writing k=|B|=1+h+m and rearranging the count over the integers gives the
all-size square-form necessary condition

    (ℓ−h)² + ℓ + h ≤ k² + k − 546.

The midpoint exclusion establishes k=1+h+m. For general finite sets satisfying
the stated hypotheses, this square form is an independently reviewed hand
consequence of the coverage bound.

**PROVEN in Lean.** For terminal classes of proper saturated colourings,
[`TerminalHighLow546.terminal_bound`](../../lean/ClassicalSchur/TerminalHighLow546.lean)
formalizes the original coverage bound, and
[`TerminalHighLowQuadratic546.terminal_quadratic`](../../lean/ClassicalSchur/TerminalHighLowQuadratic546.lean)
formalizes the square form directly. Neither theorem assumes `NoFive`. The
general finite-set statements above have the independently reviewed hand proof
below.

## Counting the covers

The midpoint 273 is not in B, because 273+273=546. Thus the 272−h sites in
[274,545] outside H need blockers. None can be half a member of B, since
twice such a site exceeds 546. For each blocker, consider its type:

* A difference involving 546 and a member of C contributes at most m values.
  A difference between 546 and H lies below 274; sums with 546 are too large.
* For each pair (a,c) ∈ H×C, the sum a+c and difference a−c contribute at
  most one high value unless c ≤ 135. Indeed, both being in [274,545] would
  require 274+c ≤ a ≤ 545−c, so 2c ≤ 271. Across all pairs this contributes
  at most h(m+ℓ) values.
* A sum of two members of C contributes at most m(m+1)/2 values, counting
  unordered pairs with repetition. Subtract the ℓ(ℓ+1)/2 pairs with both
  members in [1,135], whose sums do not reach the high interval.

Differences within C and within H are below 274, and sums within H exceed
546. All possible blockers have therefore been counted. Repeated values only
make the upper bound larger, giving the inequality.

## Geometric and low-pair deficits

**PROVEN in Lean.** The count can be sharpened using the actual low sites. Put

    D = ∑_{c∈C∩[1,135]} max(0, h−(272−2c))
      + ∑_{c∈C∩[136,272]} max(0, h−2(272−c)),
    Z = #{unordered pairs from C, with repetition, whose sum is ≤273}
        − ℓ(ℓ+1)/2.

Then the same hypotheses give the stronger necessary condition

    D + Z ≤ m + h(m+ℓ) + m(m+1)/2 − ℓ(ℓ+1)/2 − (272−h).

For each c≤135, a high site a can give both high values a−c and a+c only
when a∈[274+c,545−c]. This interval has exactly 272−2c integer sites, so
at most min(h,272−2c) of the h indexed pairs for c can contribute two high
values. The original count gave all h such pairs a second contribution;
subtracting the resulting deficit is safe for each c separately. For
c≥136, the high sites giving either high value lie in the disjoint intervals
[274,545−c] and [274+c,545], with 2(272−c) sites altogether. The original
count allows one contribution from each of h pairs, so the second sum in D
subtracts their unavoidable deficit. Overlap among blocker values only makes
the upper bound looser.

The original low-pair count already removes the ℓ(ℓ+1)/2 pairs of small
sites. Z removes the other low pairs whose sum is at most 273; these cannot
cover a high site either. This subtraction concerns a separate blocker type.
Writing r=m−ℓ, at most c−1 of the r low sites in [136,272] can exceed
273−c, so

    Z ≥ ∑_{c∈C∩[1,135]} max(0, r−c+1).

These refinements assume neither `NoFive` nor a colouring of the complement.
The following profile-specific exclusions follow by comparing D+Z to the
available budget in the displayed inequality; they do not rule out all sets
of these sizes.

**PROVEN in Lean for the component counts.**
[`TerminalGeometric546`](../../lean/ClassicalSchur/TerminalGeometric546.lean)
proves the indexed-pair deficit bounds separately for low sites at most 135
and in [136,272].
[`TerminalLowPairDeficit546`](../../lean/ClassicalSchur/TerminalLowPairDeficit546.lean)
counts the additional unusable unordered pairs and bounds useful low sums;
its exact count assumes L⊆C and every element of L at most 135. These finite-set
ingredients passed independent source and axiom review and the integrated
build.

The general finite-set theorem
[`TerminalGeometricCoverage546.coverage_bound`](../../lean/ClassicalSchur/TerminalGeometricCoverage546.lean)
now proves the combined D+Z bound for C⊆[1,272] and H⊆[274,545], assuming
every high site outside H is a sum or positive difference of elements of
{546}∪C∪H. `badPairs_card` identifies the theorem's pair count with Z.
This theorem passed a targeted single-file check, independent review with
standard axioms, the integrated build, and the comparator axiom audit.

[`TerminalGeometricSaturated546.set_bound`](../../lean/ClassicalSchur/TerminalGeometricSaturated546.lean)
proves the combined bound for every maximal sum-free B⊆[1,546] containing
546; `word_bound` specializes it to proper saturated six-colour words.
Both passed a targeted check, independent source and standard-axiom review,
the integrated library build, and the comparator axiom audit.

[`TerminalLowPairDeficit546.summed_small_deficit`](../../lean/ClassicalSchur/TerminalLowPairBounds546.lean)
formalizes the displayed lower bound on Z for finite C and L with L⊆C,
every element of C at most 272, L⊆[1,135], and every element of C\L at
least 136. The targeted declarations
[`TerminalGeometricProfiles546.exclude_132_268` and `exclude_133_269`](../../lean/ClassicalSchur/TerminalGeometricProfiles546.lean)
prove the [132,135]/[268,272] exclusions in the first and third rows, and the
[133,135]/[269,272] exclusions in the second and fourth rows, for arbitrary
maximal sum-free terminal sets under the listed profiles. Independent reviews,
the full library build, and the comparator axiom audit passed.
[`TerminalGeometricLowProfiles546.exclude_small_25` and `exclude_one_three_26`](../../lean/ClassicalSchur/TerminalGeometricLowProfiles546.lean)
prove the remaining tiny-site and 1-and-3 coexistence exclusions for the
listed profiles at the same arbitrary maximal sum-free set scope. Their
independent source and standard-axiom review, full library build, and
comparator axiom audit passed. Thus all restrictions listed in the table have
Lean proofs.

| Size k | h | ℓ | Deficit budget | Forbidden low-site pattern |
|---:|---:|---:|---:|---|
| 25 | 13 | 4 | 3 | Any c in [1,4], [132,135], or [268,272] |
| 25 | 12 | 3 | 4 | Any c in [1,5], [133,135], or [269,272] |
| 26 | 16 | 5 | 7 | Any c in [132,135] or [268,272] |
| 26 | 15 | 4 | 8 | Any c in [133,135] or [269,272]; also 1 and 3 cannot both occur |

For example, in the first row the original upper bound is 262 while 272−h
is 259. A low site c∈[132,135] contributes at least 5 to D, exceeding the
budget 3. In the last row, sites 1 and 3 contribute at least 6 and 4 to the
lower bound on Z, exceeding the budget 8. `Large` remains open.

## Consequences for 26 sites

If h ≥ m, then the right side is at most m(2h+1): the difference is

    (m−ℓ) · (h − (m+ℓ+1)/2) ≥ 0,

with the case ℓ=m giving zero directly. Because |B| = 1+h+m, a 26-site set
has m=25−h. The inequality excludes h≥19. At h=18 it gives m=7; substituting
ℓ≤6 makes the upper bound at most 248, below 272−18=254. Therefore h=18
forces ℓ=7: all seven low sites lie in [1,135].

**PROVEN in Lean.** For terminal classes of proper saturated colourings,
[`no_nineteen_high_of_card_26`](../../lean/ClassicalSchur/TerminalHighLow546.lean)
formalizes the exclusion h≥19, and
[`eighteen_high_low_le_135`](../../lean/ClassicalSchur/TerminalHighLow546.lean)
shows that each low terminal site is at most 135 when the terminal class has
26 sites and h=18. The cross-size table below remains a hand-proof consequence.

For the h≥19 check, the upper bound minus the required count is
(25−h)(2h+1)−(272−h), which is negative at h=19 and decreases as h increases
through 25.

At k=26 the square-form right side is 156. The separate
[`TerminalHigh546.high_of_maximal`](../../lean/ClassicalSchur/TerminalHigh546.lean)
theorem gives h≥1. Together with 0≤ℓ≤m=25−h, the square bound permits the
following integer ranges:

| High sites h | Permitted ℓ |
|---:|---:|
| 1–7 | 0 ≤ ℓ ≤ h+11 |
| 8–12 | 0 ≤ ℓ ≤ 25−h |
| 13–18 | h−11 ≤ ℓ ≤ 25−h |

For example, ℓ≥h+12 makes the square-form left side exceed 156 because h≥1;
when h≥13, ℓ≤h−12 also makes it exceed 156. These ranges are only necessary
conditions from this count, not existence claims or exclusions of all
remaining `Large` cases. Their derivation is a hand proof.

## Other terminal-class sizes

**PROVEN.** The same count gives these necessary conditions for saturated
sum-free terminal sets containing 546. The table's cross-size entries are
hand-proof consequences:

| Terminal-class size | Excluded high-site counts |
|---:|---:|
| 25 | h ≥ 17 |
| 26 | h ≥ 19 |
| 30 | h ≥ 24 |
| 35 | h ≥ 31 |
| 40 | h ≥ 36 |

For each row, write m=|B|−1−h. At its stated threshold h≥m and
m(2h+1)<272−h; the difference between those two sides decreases as h
increases. The displayed general inequality also applies to other sizes and
does not by itself exclude all of `Large`.

The coverage argument was independently reviewed. It excludes these finite
terminal-set subcases but does not exclude the remaining cases of `Large` or
prove S(6)=545.
