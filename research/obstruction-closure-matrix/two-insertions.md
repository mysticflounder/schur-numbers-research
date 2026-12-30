# Two insertions at size 24

19 December 2026. This is a refinement of the [weighted terminal
bound](terminal-saturation.md). All sums allow equal summands.

## Claim

**PROVEN in Lean.** For a sum-free B ⊆ [1,546] of size 24 containing 546, two distinct
sites can be added together while keeping the set sum-free.

Write P for the sites in [1,546] outside B individually admissible for insertion.
Suppose no two can be added together. For any x < y in P, a new forbidden
triple must use both, so y = 2x, y−x ∈ B or y+x ∈ B. In particular
at most two sites in P exceed 273. Otherwise their three differences
would belong to B and the two consecutive differences sum to the third.
The site 273 itself is forbidden by 546.

## Weighted count

Use t = π/364, w(x) = 1−cos(tx), W = ∑_{x=1}^{546} w(x) and
C = ∑_{b∈B} cos(tb). The [telescoping identity](terminal-saturation.md#a-proof-using-cosine-weights)
gives W = 546.5 + ½ cot(π/728) > 662, for instance by π < 22/7,
sin u ≤ u and cos u ≥ 1−u²/2 at u = π/728.

Count members, unordered sums with repetition, positive differences and
halves as in the earlier proof, and add P to cover every remaining site.
Before excluding out-of-range sums the members contribute 24−C and the
sums and differences contribute 24²−C² + ∑ sin²(tb). The latter sum
accounts for the extra half of the diagonal. Remove the unusable
546+b once for every b including 546. Also remove the sum b+b for
273 < b < 546, worth 2 sin²(tb). Dropping just sin²(tb) of that
saving suffices. Allow 1−cos(tb/2) for a half even when b is odd.
Lean uses w(⌊b/2⌋), which is at most this allowance since w increases
on [0,273].
Since cos(t(546+b)) = sin(tb) and −C²−C ≤ 1/4, this gives

    W ≤ 600.25 + ∑_{b∈B} f(b) + ∑_{x∈P} w(x)
    f(b) = 1_{b≤273 or b=546} sin²(tb) − cos(tb/2) + sin(tb).

In particular f(546) = √2/2 < 0.71. The endpoint diagonal was removed
only once.

For b < 546 put u = tb and c = cos u. We have f(b) ≤ 11/8, with
f(b) ≤ 1/2 when b ≤ 90 or b ≥ 364. The details are as follows.

* For b ≤ 90, sin u ≤ cos(u/2) and sin²u ≤ 1/2.
* For b ≥ 364, sin u − cos(u/2) = cos(u/2)(2 sin(u/2)−1) ≤ 0.
  For 273 < b < 364, f(b) ≤ 1.
* For b ≤ 273 with c ≥ 0, use cos(u/2) ≥ √2/2. When −1/2 ≤ c ≤ 0,
  squaring gives cos(u/2) ≥ (2+c)/3. Thus f(b) ≤ 4/3−c/3−c² ≤ 49/36.
  For c ≤ −1/2 use sin²u ≤ 3/4 and cos(u/2) ≥ cos(3π/8) > 3/8.

## Charge each admissible site to a blocker

If P has a member below 273 let y be the largest such member.
For each x < y in P except y/2, choose b = y−x or y+x in B.
These choices are injective since the two ranges are disjoint and
each sign determines x. None is 546. If x ≤ 182 then w(x) ≤ 1.
Otherwise b ≤ 90 or b ≥ 364, and w(x) ≤ 1 + √2/2 < 1.71.
Either way f(b)+w(x) ≤ 19/8. The same upper bound works for each
unassigned b below 546.

The unmatched y contributes at most 1.71 and a possible y/2 contributes
at most 1−cos(3π/8) < 5/8. If no y exists both costs vanish.
Together the two high sites cost at most 4. Hence

    W ≤ 600.25 + 23·19/8 + 0.71 + 1.71 + 5/8 + 4 = 661.92 < 662.

This contradiction proves the claim.

## Individual insertions

**PROVEN in Lean.** For any sum-free B containing 546 in this interval
with k = |B| ≤ 24, there are at least seven individually admissible sites.
Adding P to the original weighted cover gives

    662 < W ≤ k² + 3k + 1/4 + 2|P| ≤ 648.25 + 2|P|.

Deleting any site below 546 from a terminal class of size 25 therefore
leaves at least six choices besides restoring the deleted site.
This counts individual choices. It does not guarantee that all six
can be inserted together or that the deleted site can change colour.

## Implication for colourings

Suppose a proper colouring through 546 exists. If one has at most
24 sites of the colour of 546, enlarge that class to exactly 24 by
single insertions using the previous lower bound on maximal classes.
The two insertions then give at least 26 sites. Every other colour only
loses sites. Ordered saturation retains these 26, hence at least 25
splits. The same conclusion follows immediately if any colouring already
has at least 26 terminal sites.

The remaining alternative is that **every** proper word through 546
has exactly 25 sites in its terminal class. In this alternative each
of the 24 terminal sites below 546 must be blocked in every other
colour. Moving even one of them would produce a word with 24 terminal
sites. This remains true under arbitrary proper recolourings of the
complement keeping the terminal class fixed. The size-25 alternative is
[excluded in Lean](small-certificate/README.md). The alternative with at least 26 terminal
sites still needs to be excluded.

**PROVEN in Lean.** A class of 24 sites admits [three insertions](small-certificate/three/README.md)
at once. So if no proper word has more than 26 terminal sites, every
proper word has 25 or 26, and at least 24 split pairs.

**PROVEN in Lean.** If the largest number of terminal sites in a proper word through 546
is 27, 28, 29, 30, 31 or 32, some word attaining it has at least 18, 16, 14, 12, 9 or 2 terminal
sites that are blocked in all five other classes, [also after exchanges](small-certificate/exchange/README.md).

**PROVEN in Lean.** A proper word through 546 with at most four split pairs gives one with at least 75
terminal sites, and one with at most six split pairs gives one with at least 46
([statement and argument](small-certificate/few-sites/README.md)). For six split pairs a
[paper argument with a computation](small-certificate/rotations/README.md) gives 75.

## A high terminal site

**PROVEN in Lean.** In any proper word through 546 whose terminal colour
is saturated, the colour of 546 occurs at some site in [274,545]. This
applies to `Normal` words, since `Normal` includes terminal saturation.
No split-count hypothesis is needed. More generally, an inclusion-maximal
sum-free subset of [1,546] containing 546 has a member in [274,545].

**PROVEN in Lean, conditional on `Large`.** Every proper word through 546,
without an ordering hypothesis, has a terminal-colour site in [274,545].
Here `Large` is the still-open exclusion of proper `Normal` words with at least
26 terminal sites and at least 25 splits. Neither this conclusion nor the
saturated result closes `Large` or the upper bound on S(6).
See [`TerminalHigh546`](../../lean/ClassicalSchur/TerminalHigh546.lean).

## Lean verification

**PROVEN in Lean.** [`six_others`](../../lean/ClassicalSchur/TerminalGrowth546.lean)
counts the replacement choices. In [`TerminalTwo546`](../../lean/ClassicalSchur/TerminalTwo546.lean),
`two` proves simultaneous insertion, `grow_small` produces a proper
word with exactly 26 terminal sites from one with at most 24, and
`escape` gives the same conclusion from a nonrigid class of size 25.

**PROVEN in Lean, conditional on `Large`.** If there is no ordered
representative with at least 26 terminal sites and at least 25 splits,
`rigid_all` gives size 25 and rigidity for every proper word through 546.
The obligation `Small` rules out an ordered size-25 word with
at least 24 splits under that universal rigidity hypothesis.

**PROVEN in Lean.** `Small` holds, by a [kernel-checked certificate](small-certificate/README.md).

**PROVEN in Lean, conditional on `Small` and `Large`.**
`schurNumber_six_of_two` concludes S(6) = 545. With `Small` proved,
[`schurNumber_six_of_large`](../../lean/ClassicalSchur/TerminalNoSmall546.lean)
needs only `Large`.
The [library audit](../../lean/comparator/six/Audit.lean) checks these results
against `propext`, `Classical.choice` and `Quot.sound`.
