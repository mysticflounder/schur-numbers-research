# Five-color common-core instance

**EMPIRICALLY VERIFIED, conditional on the encoding.** For each integer
110 ≤ a ≤ 128, the complement of
`B_a = [a, 2a−1] ∪ [4a−1, 546]` contains `[1,109]` and `[2a,2a+218]`.
The ordinary Schur triples in those regions are preserved by translating
`[2a,2a+218]` to `[220,438]`: two low sites sum to at most 218, below the
upper region, and two upper sites sum to more than its maximum. Any proper
six-coloring with terminal color class `B_a` would therefore restrict to a
proper five-coloring of `[1,109] ∪ [220,438]`. An independently certified
UNSAT result for this single five-color instance would exclude all 19 sets.
For 111 ≤ a ≤ 128 a SAT result would provide only a partial coloring.
For a = 110 the instance is exactly `[1,546] ∖ B_110`, since 2a = 220,
2a+218 = 438 and 4a−1 = 439. A SAT model together with `B_110` as the
sixth class would then be a proper six-coloring of `[1,546]`; see the
[large-branch survey](../large-branch-survey-2026-12-21.md#the-dense-terminal-classes-form-one-instance-family).

**The SAT status is UNKNOWN. No UNSAT certificate or SAT witness is provided.**
Kissat returned UNKNOWN for both the base and symmetry variants below, each
after a 115-second limit. The two runs were sequential; a supervisor sampled
RSS every 0.5 seconds and killed the solver above 4 GiB. This was a sampled
monitor, not a hard memory limit. Incomplete proof traces were discarded.

## Encoding

For each of 328 sites and five colors, one Boolean variable records whether
the site has that color. Exactly-one clauses are included for each site.
For every contained ordinary Schur triple `x ≤ y`, `x+y=z`, one clause per
color forbids a monochromatic triple. Equal summands are included, with the
repeated literal removed. The color of site 1 is fixed to 0, which is valid
under a global color permutation.

The optional `--sym` encoding additionally requires that, within sites
1 through 109, each color `c>0` occur only after color `c−1` has appeared.
Any assignment can be relabeled in order of first occurrence in the low
region, with any colors absent there assigned afterward, so this constraint
preserves satisfiability.

There are 20,846 triples: 2,970 low-only and 17,876 mixed, including 54
triples with equal summands. The base CNF has 1,640 variables and 107,839
clauses; the symmetry variant has 1,640 variables and 108,275 clauses.
`audit.py` independently enumerates triples by their sum target and checks the
entire generated clause multiset, including the color-symmetry clauses when
selected. Passing the audit checks the encoding; it does not determine SAT
status or verify a solver proof.

## Generate and audit

These scripts use only the Python 3.8+ standard library. From the repository
root, using `uv` to run Python:

```sh
mkdir -p scratch/common-core
UV_CACHE_DIR=scratch/.uv-cache uv run python research/obstruction-closure-matrix/common-core/generate.py scratch/common-core/base.cnf
UV_CACHE_DIR=scratch/.uv-cache uv run python research/obstruction-closure-matrix/common-core/generate.py --sym scratch/common-core/sym.cnf
UV_CACHE_DIR=scratch/.uv-cache uv run python research/obstruction-closure-matrix/common-core/audit.py scratch/common-core/base.cnf
UV_CACHE_DIR=scratch/.uv-cache uv run python research/obstruction-closure-matrix/common-core/audit.py --sym scratch/common-core/sym.cnf
shasum -a 256 scratch/common-core/base.cnf scratch/common-core/sym.cnf
```

Both programs accept an arbitrary CNF path. Expected SHA-256 digests:

| Encoding | SHA-256 |
| --- | --- |
| Base | `540894942492a14e2005830356199c6d0691ba1aa940152b8afd8f290f4fc0aa` |
| Symmetry | `457dc446d25f060b3ed8c80aa85817f87d7a92901ccb96a158a886bfdde5f24a` |

A future UNSAT claim needs a complete proof trace checked by an independent
proof checker, as well as review of the encoding-to-coloring argument. A
future SAT claim needs independent checking of the decoded coloring against
all contained triples.

A [relaxed witness](../relaxed-common-core.md) satisfies all mixed triples and
the low-only triples through 50, but violates 92 later low-only triples. It is
not a satisfying assignment for this full instance.
