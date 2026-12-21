# A nonsaturated survivor of selected aggregate bounds

**EMPIRICALLY VERIFIED.** The set

    A = [91,98] ∪ [230,241] ∪ [274,277] ∪ {546}

is sum-free and has 25 sites, but is **not saturated**: 354 individual sites
can be inserted while preserving sum-freeness. This example does not refute
any theorem about maximal sets, give a six-colouring, or close `Large`.
It illustrates the limits of the numerical bounds checked below when they
are considered without full saturation.

Let C=A∩[1,272], L=C∩[1,135], R=C\L, H=A∩[274,545], E count even
members and o count odd members. The profile is

    |C|=20, |L|=8, |R|=12, |H|=4, E=13, o=12.

It has no sites in [1,90] or [364,545]. The checker verifies these necessary
numerical conditions from the cited saturated-set arguments, without claiming
that their maximality hypotheses hold for this set:

* The [original high–low count](high-low-obstruction.md) has slack S=38;
  the [overlap bound](joint-deficit-profiles.md) requires 32. The geometric
  and low-pair deficits D and Z are both zero, and there are no small–large
  pairs summing to 272 or 273. Thus the boundary refinement is also satisfied.
* The [global and odd-site coverage bounds](saturated-size-coverage.md) read
  521≤603 and 261≤325. The [odd/even parity bound](large-branch.md#odd-and-even-terminal-sites)
  reads 136≤300; the high–low square bound reads 28≤104.
* The [weighted profile inequality](weighted-size25-profile.md) reads
  300<4392, and the independently audited at-most-nine bound for sites in
  [1,90] is satisfied numerically. The size-25 high-site bound h≤13 and the
  conditional bound h≤5 ⇒ |L|≤11 also hold numerically.

These checks do not test the signed trigonometric weighted inequality or
establish that the set satisfies every known consequence of saturation.

## Direct blocker check

Among the 268 high sites outside A, endpoint differences cover 20, high–low
pairs cover 26 distinct sites, and low–low sums cover 42 distinct sites;
their union contains 88 sites. The remaining 180 high sites have no blocker
and can each be inserted. There are 80 eligible indexed high–low contributions
versus a nominal 112, so the actual pair loss is 32 even though the separate
coarse geometric deficit D is zero.

Run the standalone standard-library checker from the repository root:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/check-aggregate-survivor-25.py
```

It checks sum-freeness, the stated numerical inequalities and all individual
insertions, including doubled summands. No floating-point calculation is used.
