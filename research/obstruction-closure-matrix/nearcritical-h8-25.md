# A near-critical size-25 profile

**PROVEN in Lean.** Let A⊆[1,546] be maximal
sum-free, contain 546, and have |A|=25. Write L=A∩[1,135],
R=A∩[136,272] and H=A∩[274,545]. If |H|=8 and |L|=12, then |R|=4.
At least 46 of the 48 pairs (c,d)∈L×R satisfy c+d≥274. Moreover, for
every high b∈H and every d∈R, neither b−d nor b+d is in [274,545]. In
particular, with d₀=min R,

    H ⊆ [546−d₀, 273+d₀].

This is a necessary condition for one profile, not an exclusion of that
profile or a proof of `Large`.

[`TerminalNearcriticalH8546.P9Accounting.maximal_profile`](../../lean/ClassicalSchur/TerminalNearcriticalH8546.lean)
proves the 46-edge and universal deficiency statements under this 25-site,
h=8, |L|=12 profile; it does not require nine sites in [1,90]. The enclosure
is a hand consequence of deficiency. The Lean result passed independent
review, the full library build, and the comparator axiom audit with standard
axioms. The hand argument below explains the result.

## The deficit argument

The original high-blocker count has slack S=34 for this profile. Form the
bipartite graph on L and R with an edge when c+d≥274; write e for its edge
count. The 48−e nonedges each consume an unusable low-pair contribution.
For each b∈H, call a small endpoint deficient if fewer than both of b±c are
high, and a large endpoint deficient if neither b−d nor b+d is high. The
deficient endpoints cover every edge: the high eligibility regions for an
edge's endpoints are disjoint. Each endpoint
covers at most 12 edges. Therefore the actual high–low pair loss is at least
8⌈e/12⌉, giving

    34 ≥ 48−e + 8⌈e/12⌉.

Checking e=0 and the ranges 1–12, 13–24, 25–36, and 37–48 shows e≥46.
Consequently every vertex in R has at least 10 neighbours and each high site
has at least four deficient endpoints. If a large-low endpoint d were
nondeficient at one high site b, at least its 10 small neighbours would be
deficient there. The other seven high sites each lose at least four
contributions, giving at least 10+7·4=38 losses, more than S. Thus every
large-low endpoint is deficient at every high site. The enclosure follows
by applying b+d≥546 and b−d≤273 to the smallest member of R.

## A nonsaturated near-critical example

**EMPIRICALLY VERIFIED.** The following set is sum-free and has the profile
|A|=25, |L|=12, |R|=4 and |H|=8; it also has exactly nine sites in [1,90]:

    L = {5,75,77,79,81,83,85,87,89,91,93,95}
    R = {265,267,269,271}
    H = {375,377,379,381,383,385,387,389}
    A = L ∪ R ∪ H ∪ {546}.

It has 46 graph edges and obeys the enclosure. Its original slack is 34,
the **actual** high–low indexed loss is 32, and the unusable low-pair count
is 2. The separate coarse geometric deficit D is only 8; it must not be
confused with the actual loss. There are 88 blocked high sites among 264
high nonmembers, leaving 176 individually insertable high sites and 357
individually insertable sites in total. The set is not saturated and does
not witness or refute the maximal-set result.

The standalone standard-library checker verifies the counts, sum-freeness,
enclosure and each insertion, including doubled summands:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/check-nearcritical-h8-25.py
```
