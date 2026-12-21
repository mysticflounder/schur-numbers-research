# A joint blocker-deficit bound

**PROVEN in Lean.** Let B⊆[1,546] be maximal
sum-free and contain 546. Put C=B∩[1,272], H=B∩[274,545], h=|H|,
m=|C|, ℓ=|C∩[1,135]| and r=m−ℓ. Define the slack in the original
[high-blocker count](high-low-obstruction.md) by

    S = m + h(m+ℓ) + C(m+1,2) − C(ℓ+1,2) − (272−h).

Then the stronger necessary condition is

    S ≥ min(ℓ,r) · min(h,max(ℓ,r)).

It uses maximality and sum-freeness, without `NoFive`. It does not close
`Large` or S(6).

[`TerminalActualDeficitCoverage546.set_overlap_bound`](../../lean/ClassicalSchur/TerminalActualDeficitCoverage546.lean)
proves the full min-bound for arbitrary maximal sum-free B in [1,546]
containing 546. Its natural-number subtraction is the slack S because the
original coverage inequality makes S nonnegative. The theorem passed a
targeted Lean check, independent audit, full integrated build, and comparator
axiom audit with standard axioms.
The stronger boundary-pair inequality below is also formalized in Lean.

## Sharpness of the local loss count

**EMPIRICALLY VERIFIED.** The set

    B = {1,137,546} ∪ {280+3j : 0≤j≤12}

is sum-free, with k=16, h=13 and ℓ=r=1. Its high–low blockers b±1 and
b+137 give 39 distinct high sites; the endpoint blockers 409 and 545 add two,
and the low–low sum 274 adds one. These 42 distinct sites fall one short of
the original nominal capacity 43. Thus the local indexed-loss bound of one
is sharp for this set.

Site 4 can be inserted while preserving sum-freeness, so this set is not
saturated. Its original slack is S=−216; it does not establish equality in
the saturated-set slack theorem. A standalone checker verifies the set,
blockers and insertion:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/check-joint-sharpness.py
```

## Joint-loss proof

If ℓ=0 or r=0 the claim is S≥0, the original coverage inequality. Otherwise
form a bipartite graph between the ℓ small low sites c≤135 and the r large
low sites d≥136, with an edge when c+d≥274. Let e be its number of edges and
M=max(ℓ,r). The ℓr−e nonedges are distinct unordered small–large pairs
whose sums are at most 273; those pairs cannot provide high blockers, so
they account for at least ℓr−e losses from the original low-pair count.

For an edge (c,d), the high sites b that allow both high values b−c and b+c
lie in [274+c,545−c]. The high sites that allow either high value for d lie
in [274,545−d]∪[274+d,545]. These regions are disjoint because c+d≥274.
Thus for each high b at least one endpoint of each edge loses one of its
nominal high–low contributions. The deficient endpoints cover all e edges,
and each endpoint covers at most M edges. Summing over the h high sites, M
times the actual high–low pair losses is at least he. These are actual losses
in the indexed-pair count, not a claim about the earlier coarse geometric D.

The high–low and low-pair losses concern separate blocker categories, hence

    S ≥ (h e)/M + ℓr−e.

If h≥M this is at least ℓr. If h≤M, use e≤ℓr to obtain at least hℓr/M.
These are precisely min(ℓ,r)·min(h,M) in the respective cases.

## Boundary-pair refinement

**PROVEN in Lean.** Put
M=max(ℓ,r), p=min(ℓ,r), and let t count small–large pairs whose sums are
272 or 273. Then the same hypotheses give the stronger conditional bound

    M·S ≥ M·p·min(h,M) + t·max(M,h).

[`TerminalBoundaryOverlap546.set_boundary_bound`](../../lean/ClassicalSchur/TerminalBoundaryOverlap546.lean)
proves this for arbitrary maximal sum-free B⊆[1,546] containing 546, including
empty sides. The inequality is vacuous when M=0. Targeted checking,
independent standard-axiom review, the integrated build, and comparator axiom
audit passed.

Indeed, let e count small–large pairs summing at least 274. Both those e
pairs and the t boundary pairs have sums at least 272, so the same disjoint
eligibility argument makes their endpoints cover all e+t pairs at every
high site. An overlap between the eligible regions would require c+d≤271,
so they are disjoint even when the sum is exactly 272. Consequently M times
the actual high–low pair losses is at least
h(e+t). The low-pair count loses at least ℓr−e pairs, including the t
boundary pairs; these losses occur in a separate blocker category. Thus

    M·S ≥ h(e+t) + M(ℓr−e),    e ≤ ℓr−t.

When h≥M, the right side is at least Mℓr+ht. When h≤M, using the upper
bound on e gives at least hℓr+Mt. These are the two cases in the displayed
bound. If t>0, the integer S exceeds the earlier lower bound by at least one,
even when h=0. The argument does not assert that boundary pairs must exist or
exclude an entire profile by itself.

## Consequences for sizes 25 and 26

Combining the bound with the earlier high-site bounds and integer profile
constraints gives the following necessary lower bounds on ℓ. They do not
assert that any profile is attainable or exclude the remaining profiles.

| Size k | h | Minimum ℓ |
|---:|---:|---:|
| 25 | 10 | 10 |
| 25 | 11 | 9 |
| 25 | 12 | 8 |
| 25 | 13 | 8 |
| 26 | 13 | 5 |
| 26 | 14 | 6 |
| 26 | 15 | 6 |
| 26 | 16 | 7 |

For example, the whole profiles (k,h,ℓ)=(25,13,4) and (25,12,3) are
excluded. Other sizes and profiles remain open.

**PROVEN in Lean, targeted check.**
[`TerminalJointGeometric546.exclude_fourteen_profiles`](../../lean/ClassicalSchur/TerminalJointGeometric546.lean)
excludes the following 14 profiles for arbitrary maximal sum-free
B⊆[1,546] containing 546, without `NoFive`. It uses a simpler two-branch
joint-deficit criterion.
Independent source review, standard-axiom checks, the full integrated build,
and the comparator axiom audit passed.

| k | Lean-excluded pairs (h,ℓ) |
|---:|---|
| 25 | (4,13), (5,14), (6,15), (7,16), (10,1), (11,2), (12,3), (13,4), (13,5) |
| 26 | (12,1), (13,2), (14,3), (15,4), (16,5) |

As a numerical comparison, among profiles satisfying only the original
S≥0 inequality and h=1,…,13 for k=25, this bound excludes 73 of 175; for
k=26 and h=1,…,16, it excludes 25 of 224. These counts do not incorporate
other known constraints or assert realizability of any profile.

**PROVEN in Lean.**
[`TerminalOverlapProfileCensus546`](../../lean/ClassicalSchur/TerminalOverlapProfileCensus546.lean)
formalizes this comparison and proves that every profile in its rejected
collection is impossible for a maximal sum-free B⊆[1,546] containing 546.
For each size the baseline enumerates h in the stated range and every integer
ℓ with 0≤ℓ≤m=k−1−h, retaining exactly those satisfying the original S≥0
coverage bound. Its cardinality and the number rejected by the stronger
min-bound are respectively 175 and 73 at size 25, and 224 and 25 at size
26. These are counts of numerical profiles under that baseline, not counts
of sets or witnesses for the remaining profiles. The declarations passed
targeted Lean checking, independent standard-axiom review, the integrated
build, and comparator axiom audit.
