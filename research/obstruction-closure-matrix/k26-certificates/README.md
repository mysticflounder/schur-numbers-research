# Size-26 terminal-set certificates

This bundle records the finite evidence for the size-26 terminal-set route.
**PROVEN in Lean.** Under the explicit maximal-set hypotheses,
`Upper26Conclusion.high_at_most_fourteen` bounds the high count by 14, and
`Upper26Conclusion.low_at_least_eleven` gives at least 11 low sites. The
private note also records a paper proof conditional on its two integer
checks; the public Lean result uses separate kernel-checked minimum tables.
Neither theorem asserts that a size-26 terminal set exists.

## Theorem interfaces

[`Upper26Conclusion.high_at_most_fourteen`](../../../lean/ClassicalSchur/Upper26Result.lean)
states that an inclusion-maximal sum-free subset of [1,546] containing 546
with cardinality 26 has at most 14 members in [274,545]. Its Lean proof uses
the two kernel-checked minimum certificates imported by
`Upper26Finite.Certificate15` and `Upper26Finite.Certificate16`. The adjacent
[`upper26` proof note](upper26/README.md) gives the covering argument and the
independent integer replay in `upper26/tail.cpp`.

The parity-profile route has ten kernel-checked exclusions:

| High count q | Odd low count r | Odd high count s | Lean theorem |
|---:|---:|---:|---|
| 1 | 18 | 1 | `TerminalK26OtherQ1.noCoveredQ1` |
| 2 | 17 | 2 | `TerminalK26OtherQ2.noCoveredQ2` |
| 3 | 16 | 3 | `TerminalK26OtherQ3.noCoveredQ3` |
| 4 | 15 | 4 | `TerminalK26OtherQ4.noCoveredQ4` |
| 5 | 14 | 5 | `TerminalK26OtherQ5.noCoveredQ5` |
| 6 | 13 | 6 | `TerminalK26OtherQ6.noCoveredQ6` |
| 7 | 12 | 7 | `TerminalK26OtherQ7.noCoveredQ7` |
| 13 | 6 | 13 | `TerminalK26OtherQ13.noCoveredQ13` |
| 14 | 7 | 10 | `Terminal710.noMaximal710`; wrapper `Terminal710.noSaturated710` |
| 14 | 10 | 6 | `TerminalK26Q14.noMaximal106`; wrapper `TerminalK26Q14.noSaturated106` |

The first eight exclusions use generated interval-cover trees in
[`cases/other-q`](cases/other-q). The last two use the odd-pilot and q=14
trees in [`cases/odd-pilot`](cases/odd-pilot) and [`cases/q14`](cases/q14).
Their archived Lean audit logs report only `propext`, `Classical.choice`, and
`Quot.sound` for the named source theorems. The logs are provenance snapshots;
they do not audit later wrapper declarations.

[`TerminalK26Coverage.profiles_cover`](../../../lean/ClassicalSchur/TerminalK26Coverage.lean)
proves that a maximal size-26 set covered by the Upper26 bound has some
profile q ≤ 14, r ≤ 25−q, s ≤ q. The wrapper
`TerminalK26Coverage.saturated_terminal_maximal` turns the public `Saturated`
predicate on a proper word into maximality of its terminal set, and
`TerminalK26Coverage.saturated26_cases` consumes exclusions for **every**
profile in those ranges. The ten listed exclusions do not discharge that
universal premise. The coverage range has 2,000 profile indices, including
q=0; q=0, q=8…12, and other parity pairs at the covered q values remain
outside this bundle’s exclusion set.

A count of the possible reasons for each site, together with an exclusion of sets with
exactly 19 odd members, leaves **1,098** of the profile indices. See
[the list of 1,098 profiles](profiles/README.md) and
[`Capacity26.maximal1098`](../../../lean/ClassicalSchur/TerminalK26Profiles.lean).

## Replaying the arithmetic checks

From the repository root, create an ignored scratch directory and replay the
two Upper26 integer checks and the q=14 parity-price check:

```sh
work=$(mktemp -d scratch/k26-replay.XXXXXXXX)
c++ -std=c++17 -O2 -Wall -Wextra -Wpedantic -fsanitize=undefined \
  -fno-sanitize-recover=all research/obstruction-closure-matrix/k26-certificates/upper26/tail.cpp \
  -o "$work/upper26"
"$work/upper26"
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -fsanitize=undefined \
  -fno-sanitize-recover=all research/obstruction-closure-matrix/k26-certificates/q14/check.cpp \
  -o "$work/q14-check"
"$work/q14-check" < research/obstruction-closure-matrix/k26-certificates/q14/prices.txt
```

Expected summaries are two positive Upper26 margins (4,157 and 226), and
`initial=103 verified=58 left=45` for q=14. The independent modulo-four
flow replay reports 100,972 tables and 50,767 passes; `residue-replay.out`
is the saved output. `residue-cuts.cpp` independently checks all 255 bucket
cuts; its local replay output is `q14/residue-cuts.out`.

The C++ profile-tree generators and independent verifiers can be replayed
without touching Lean sources:

```sh
other=research/obstruction-closure-matrix/k26-certificates/cases/other-q
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$other/cert.cpp" -o "$work/other-cert"
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$other/verify.cpp" -o "$work/other-verify"
for q in 1 2 3 4 5 6 7 13; do
  "$work/other-cert" 20 "$q" "$((19-q))" "$q" > "$work/q$q.tree"
  cmp "$other/q$q.tree" "$work/q$q.tree"
  "$work/other-verify" "$work/q$q.tree" "$q" "$((19-q))" "$q"
done
q14=research/obstruction-closure-matrix/k26-certificates/cases/q14
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$q14/cert.cpp" -o "$work/q14-cert"
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$q14/verify.cpp" -o "$work/q14-verify"
"$work/q14-cert" 20 10 6 > "$work/q14-106.tree"
gzip -cd "$q14/cert106.tree.gz" | cmp - "$work/q14-106.tree"
"$work/q14-verify" "$work/q14-106.tree" 14 10 6
odd=research/obstruction-closure-matrix/k26-certificates/cases/odd-pilot
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$odd/cert.cpp" -o "$work/odd-cert"
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic "$odd/verify.cpp" -o "$work/odd-verify"
"$work/odd-cert" 20 > "$work/odd.tree"
"$work/odd-verify" "$work/odd.tree" --mutations
```

The q=14 certificate has 651,630 nodes and the uncompressed tree SHA-256 is
`c74e6105d46215af91073f10eb36b038ee1a07d068a7c3d7e86ac04b12c50d01`.
The q=1…7,13 generators reproduce the saved trees byte for byte. Each
independent verifier also rejects ten mutated proofs. The odd-pilot generator
reproduces a tree with SHA-256
`0eb70790b782eef48dcd338b7908fdec3419bccf854840390c271e6c3fdc2aec`.

The Python emitters in `cases/` regenerate Lean table and shard source. The
`other-q` emitters write to `lean/ClassicalSchur` relative to the working
directory and read three existing Lean proof templates there. Run them in a
scratch checkout to compare their output with the public port. The eight
profiles reproduced all 24 generated Lean bodies after stripping the public
license headers. The odd-pilot and q=14 emitters take an explicit output
directory.

## Provenance

`upper26/` and `q14/` arithmetic notes and checkers were fetched from private
repository `flound1129/schur-numbers` at commit
`cb99e1d607bd01e57034259767e85b690c28e415`; their imported content hashes are
recorded in `IMPORTED-SHA256SUMS` (these are SHA-256 file hashes, not Git blob
IDs). The interval-cover generators,
trees, verifiers and Lean-audit outputs under `cases/` were copied from the
corresponding private `docs/audits/` paths. Their local hashes are recorded in
the same manifest. The private write-up reports separate review of the
mathematical arguments and replay artifacts; these records establish the
scopes stated above, not an exclusion of all size-26 profiles or a closure of
the `Large` branch.
