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
