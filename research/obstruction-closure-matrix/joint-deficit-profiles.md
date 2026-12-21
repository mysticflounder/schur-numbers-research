# A joint blocker-deficit bound

**PROVEN, independently audited hand proof.** Let B⊆[1,546] be maximal
sum-free and contain 546. Put C=B∩[1,272], H=B∩[274,545], h=|H|,
m=|C|, ℓ=|C∩[1,135]| and r=m−ℓ. Define the slack in the original
[high-blocker count](high-low-obstruction.md) by

    S = m + h(m+ℓ) + C(m+1,2) − C(ℓ+1,2) − (272−h).

Then the stronger necessary condition is

    S ≥ min(ℓ,r) · min(h,max(ℓ,r)).

It uses maximality and sum-freeness, without `NoFive`. It does not close
`Large` or S(6).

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
joint-deficit criterion; the stronger min-bound above remains a hand proof.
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
