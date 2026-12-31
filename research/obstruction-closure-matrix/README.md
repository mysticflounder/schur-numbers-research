# S(6) obstruction closure matrix

Last full reconciliation 25 December 2026 Pacific. Schur and Ramsey bounds
updated 31 December 2026. [Proof overview](../universal-obstruction/README.md)

This snapshot records the project’s proof status and computational counts.
The numbered tasks and theorem names identify work in the full proof
development. Only some of those proofs and computations are included
in this repository.

**CONJECTURED.** S(6) = 545 for ordinary Schur colourings, including
doubled summands. The lower bound is checked. Excluding all proper
colourings through 546 remains open.

**PROVEN in Lean.** The [bounds package](../../lean-bounds/README.md)
proves S(4) = 44, R₄(3) ≤ 62 and R₅(3) ≤ 307. These results supply the
corresponding inputs wherever they appear below. The package gives
S(5) ≤ 301 and S(6) ≤ 1,836. The blueprint still needs the stronger
S(5) ≤ 160 and R₄(3) ≤ 60 inputs and both split exclusions.

**PROVEN in Lean.** The [terminal saturation argument](terminal-saturation.md)
turns any proper six-colouring through 546 into one with at least 25
sites of the colour of 546 and at least 24 split pairs. This bound
concerns a recoloured representative. The [two-insertion refinement](two-insertions.md)
leaves two cases, `Large` and `Small`, and needs no Ramsey or five-colour
input.

**PROVEN in Lean.** `Small` is excluded. A [kernel-checked certificate](small-certificate/README.md)
shows that no inclusion-maximal sum-free subset of [1,546] containing 546
has exactly 25 members. S(6) = 545 now follows from the exclusion of `Large`
alone, which remains open. The size-25 profile restrictions below predate
this result. They remain correct but are no longer needed.

**PROVEN in Lean.** Every proper word through 546 with saturated terminal
colour has a terminal site in [274,545], without a split-count hypothesis.
This includes `Normal` words. The same conclusion
for an arbitrary proper word is **PROVEN in Lean, conditional on `Large`**.
The [two-insertion notes](two-insertions.md#a-high-terminal-site) state the
hypotheses. `Large` and the S(6) upper bound remain open.

**PROVEN in Lean.** A [high–low coverage count](high-low-obstruction.md)
excludes a proper saturated terminal class with exactly 26 sites and at least
19 sites in [274,545]. With exactly 18 high sites, every low terminal site is
at most 135. An all-size square-form inequality is also formalized for proper
saturated words, without `NoFive`. The note gives hand proofs for the general
finite-set statements and consequences for other class sizes, including
necessary integer ranges for 26-site classes.

**PROVEN in Lean.** [Geometric and low-pair deficits](high-low-obstruction.md#geometric-and-low-pair-deficits)
strengthen the high–low count using the actual low-site positions. Lean
formalizes the component counts and the combined finite-set bound under an
explicit high-site coverage hypothesis. The latter passed a single-file check,
independent review with standard axioms, the integrated build, and the
comparator axiom audit. A set-level saturation theorem also passed targeted
checking, independent source and standard-axiom review, the integrated
build, and the comparator audit. Targeted Lean declarations now prove the
specified low-site range exclusions in four profiles and the generic summed
low-pair deficit; independent reviews, the full library build, and the
comparator axiom audit passed. Lean also proves the remaining tiny-site and
coexistence exclusions for the listed profiles; independent source and
standard-axiom review, the full library build, and the comparator axiom audit
passed. The argument needs no `NoFive` and does not close `Large`.

**PROVEN in Lean.** An independently audited [joint-deficit bound](joint-deficit-profiles.md)
restricts the number of small low sites across multiple size-25 and size-26
profiles of maximal sum-free terminal sets. A further Lean refinement
strengthens it when a small–large pair sums to 272 or 273. Lean also excludes
14 listed profiles via a simpler criterion; independent source review, standard-axiom
checks, the integrated build, and the comparator axiom audit passed. The full
min-bound passed a targeted check, independent audit, integrated build, and
comparator axiom audit with standard axioms. The boundary-pair refinement also
passed targeted checking, independent standard-axiom review, the integrated
build, and comparator axiom audit. None of these results assumes `NoFive` or
closes `Large`.

**PROVEN in Lean.** The linked note also checks the numerical
profile comparison: the overlap bound excludes 73 of 175 baseline profiles at
size 25 and 25 of 224 at size 26. The baseline uses 1≤h≤13 for size 25,
1≤h≤16 for size 26, 0≤ℓ≤m=k−1−h, and the original coverage inequality;
the counts do not assert that any remaining profile is realizable. Targeted
review, the integrated build, and comparator axiom audit passed.

**PROVEN in Lean for proper saturated words.** A separately audited
[saturated-set coverage count](saturated-size-coverage.md) bounds the number
of high sites by 16 at size 26 and 13 at size 25, without `NoFive`. The Lean
declarations passed single-file checks, the integrated library build, an
independent standard-axiom check, and the comparator axiom audit. The
general finite-set proof is a hand proof. This does not close `Large`.

**PROVEN in Lean.** For any inclusion-maximal sum-free subset of [1,546]
of size 26 containing 546, at most 14 members lie in [274,545] and at
least 11 lie in [1,272]. The [size-26 certificate suite](k26-certificates/README.md)
uses this bound to cover the case by 2,000 indexed parity profiles and
includes ten profile exclusions. Each profile records the number of
high sites and the numbers of odd low and high sites. The coverage theorem
applies to proper words with saturated terminal colour. These results use
neither `NoFive` nor a Ramsey bound. The full size-26 exclusion and the
larger terminal sizes remain open.

**PROVEN in Lean.** An [interval-cover bound](interval-collision-25.md)
applies to a maximal sum-free set containing 546 when its nonempty high set
has diameter w and its low sites lie in intervals of lengths a and b in
[1,135] and [136,272], respectively. It gives 275≤k+4w+3a+5b, with the
stronger 275≤k+2w+2a+4b in either stated high-endpoint strip. The general
Lean theorems permit any supplied high enclosure, with the stronger bound
requiring that enclosure to lie in a stated endpoint strip. Both passed
independent audit, targeted checking, the full integrated build, and the
comparator axiom audit with standard axioms. Neither bound closes `Large`.

**EMPIRICALLY VERIFIED.** A [nonsaturated 25-site example](aggregate-survivor-25.md)
satisfies selected aggregate numerical bounds but has 354 insertable sites,
including 180 uncovered high sites. It is not a maximal-set counterexample
or a six-colouring.

**PROVEN.** A [weighted size-25 profile bound](weighted-size25-profile.md)
restricts the numbers of low and high terminal sites for any saturated
sum-free terminal set. It is a hand proof and does not close `Large`.

**PROVEN.** An independently audited combination of the
[weighted small-site hand proof](weighted-small-site-25.md) and the Lean
[overlap bound](joint-deficit-profiles.md) shows that a maximal sum-free
25-site set containing 546 has at most 9 sites in [1,90]. It assumes neither
`NoFive` nor a colouring of the complement; `Large` remains open.

**PROVEN.** For a maximal sum-free 25-site set containing 546, the
[nine-small-site restriction](nine-small-high-25.md) shows that exactly nine
sites in [1,90] force 8 to 10 sites in [274,545], combining a Lean overlap
bound with independently audited hand blocker and weighted estimates. An
[exact rational certificate](nine-small-h10-exclusion.md) excludes 10 high
sites by a computer-assisted hand argument, leaving 8 or 9. Neither `NoFive`
nor a colouring hypothesis is assumed, and `Large` remains open.

**PROVEN in Lean.** The [near-critical structural restriction](nearcritical-h8-25.md)
applies to every maximal sum-free 25-site set containing 546 with eight sites
in [274,545] and twelve in [1,135]; it does not require nine sites in [1,90].
The theorem passed independent review, the full library build, and the
comparator axiom audit with standard axioms.

**PROVEN.** An independently audited [exact rational certificate](nine-small-h8-l12-exclusion.md),
using that restriction and the Lean overlap bound, excludes the narrower
profile that additionally has exactly nine sites in [1,90]. It does not
exclude all eight-high-site profiles or close `Large`.

**PROVEN in Lean.**
[`TerminalLowEleven546.low_le_eleven`](../../lean/ClassicalSchur/TerminalLowEleven546.lean)
shows that a maximal sum-free 25-site set containing 546 with at most five
sites in [274,545] has at most 11 sites in [1,135], without `NoFive` or a
colouring hypothesis. The full library build and comparator audit passed.

For proper saturated six-colour words, new Lean declarations give a
[parameterized high-site inequality and bounds for sizes 25–31](saturated-size-coverage.md).
They passed a single-file check, independent source and standard-axiom review,
the integrated library build, and the comparator axiom audit.
The general finite-set bounds remain hand-derived.

**UNKNOWN.** A reviewed [proof-producing SAT formulation](saturated-terminal-sat/README.md)
jointly tests arbitrary maximal sum-free terminal sets of sizes 25 and 26.
A SAT model would give a terminal set, not a six-colouring; an UNSAT claim
requires a complete certificate and independent proof-checker replay. Neither
size is closed by this formulation. Size 25 is excluded separately by the
[Lean certificate](small-certificate/README.md); size 26 remains open.
An independently reviewed [strengthened instance](saturated-terminal-sat/strengthened/README.md)
adds hand-proved arbitrary-set high caps and the Lean finite-set overlap bound;
its status is also UNKNOWN, with no complement-colouring assumption.

**PROVEN in Lean, conditional on `NoFive`.** Every proper six-colouring
through 546 has at most 181 high terminal sites. The [cap note](high181-cap.md)
also gives a separately reviewed hand classification of the equality case;
neither result closes `Large`.

**EMPIRICALLY VERIFIED, conditional on the finite encoding and checker.** A
[prefix certificate](prefix50-gap-certificate/README.md) excludes every one of
the 19 terminal sets in the [dense family](dense-terminal-family.md) when the
first 50 sites carry the specified five-colour prefix, up to colour permutation.
Other prefixes and `Large` remain open.
A [partial five-colouring](variable-prefix-gap.md) shows that the same gap
exclusion cannot follow for arbitrary prefixes from the induced Schur
constraints alone; it is not a full colouring.

**PROVEN in Lean.** [Common-difference restrictions](common-differences.md)
bound progression-bearing nonterminal colours; the associated common-core
search for the 19 dense terminal sets remains unresolved.
A [checked relaxation](relaxed-common-core.md) satisfies every low-to-high
constraint through 109 but violates low-only triples, so it is not a proper
common-core colouring.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 for the exclusions.**
The [Rule 90 census](../rule90-546/README.md) gives 143 maximal sum-free
sets containing 546 for unary seeds and power-of-two spacing. Dilations
exclude 57 complements. Both solvers returned UNKNOWN on the other 86.
A single non-five-colourable subset could exclude at most 34 of those 86
by containment. The unique candidate group of 34 shares 375 sites whose
five-colourability remains open. The census does not cover all of `Large`.

**PROVEN in Lean.** For the [375-site intersection](../rule90-546/intersection.md),
[eight single-site deletions](../../lean/ClassicalSchur/Rule90Deletions.lean)
each leave a five-colourable set of 374 sites. A non-five-colourable
subset must also meet [seven pairs](../../lean/ClassicalSchur/Rule90Pairs.lean).
The [joint extension criterion](../rule90-546/joint.md) isolates the
choices at 8 and 16. Their two colours cover at most 83 of the 103
signed sites. Every solution would differ at 46 or more sites from
each of [two](../../lean/ClassicalSchur/Rule90Distance.lean)
[near-colourings](../../lean/ClassicalSchur/Rule90Second.lean).
If both sites 8 and 16 change, the respective fixed-label distances
are at least [52 and 58](../../lean/ClassicalSchur/MinedRule90Distance.lean).
The [interval threshold](../../lean/ClassicalSchur/Rule90Map.lean) for
maps preserving individual Schur supports is 544.

**PROVEN by checked SAT, outside Lean.** On d·[1,136], at most 50 of
the 68 even-indexed sites use the colours at 2d and 4d in a proper
five-colouring. **EMPIRICALLY VERIFIED.** The
[restriction](../rule90-546/joint.md) applies to 50 of the 86 UNKNOWN
complements. Their exclusion remains open.

**PROVEN in Lean.** Any two distinct colours cover at
most 95 of the [103 signed sites](../../lean-bounds/SchurBounds/Applications.lean)
in a proper five-colouring of this intersection.

**PROVEN by direct argument.** A
[ten-run restriction](ten-run-obstruction.md) applies to every 219-site
terminal-free interval when the first 50 sites avoid the terminal colour.
Lean supplies the four small Schur bounds used in the argument.
The existence of such an interval and the exclusion of `Large` remain open.

**PROVEN in Lean, conditional on `NoFive`.** The
[colour-class size cap](dense-terminal-cap.md) bounds each of the six colour
classes by 219. A replayed Lean structure proof supplies the bridge's former
structural hypothesis. A Lean theorem strengthens the cap to 218 for colours
other than that of 546; its targeted build and standard-axiom audit passed.
A size-versus-maximum theorem also restricts each class of size at least 162;
it passed a single-file check, source review, the integrated
`ClassicalSchur SchurProofLibrary` build, and the standard-axiom audit.
`NoFive` and `Large` remain open.

**PROVEN.** The one-high-site bound for maximal terminal sets is sharp:
a [138-site example](high-site-sharpness.md) has exactly one terminal site
in [274,545]. This does not assert a six-colouring of its complement.

**PROVEN (Lean), conditional on S(5) ≤ 160.** Every proper six-colouring
through 546 has **at least five splits** without any external Ramsey bound:
[`BlueprintS6.five_le_mixedLabels_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean)
combines `no_outside18_of_noFive`, `no_sevenPair_of_noFive`,
`no_sevenLast_of_noFive` and the Ramsey-free exclusions in
[`Initial13Exclusion`](../../lean/ClassicalSchur/Initial13Exclusion.lean),
[`Signature905Exclusion`](../../lean/ClassicalSchur/Signature905Exclusion.lean)
and [`OtherSignaturesExclusion`](../../lean/ClassicalSchur/OtherSignaturesExclusion.lean).
The earlier empirical checks in
[the four-split replay](../../docs/skeptic-Centre-and-sevenLast-2026-12-19.md#four-split-replay)
and the older R₄(3) ≤ 60 replay of the last 85 assignments are retained below
for comparison.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 161 and the shared
mathematical deductions and graph checks.** The [five-split calculation](../five-splits-546/README.md),
with the [162-site extension](../five-split-strengthening/threshold.md),
gives a minimum of six splits without external R₄ or R₅ bounds. Independent
coverage and alternate graph replays have passed; a complete independent
audit of the shared deductions and mark data remains open. The case of
six or more splits remains open.

**PROVEN (Lean), conditional on S(5) ≤ 161, `Old161GraphCertificate`
and `New162GraphCertificate`.**
[`six_le_mixedLabels_of_schurNumber`](../../lean/ClassicalSchur/Threshold162Closure.lean#L168)
gives at least six splits in a proper word through 546.
The [Lean status](../five-split-strengthening/lean-status.md) lists what
the two graph replays still have to supply.

Some results below still rely on internal Lean files or computational
records. The [public Lean blueprint](../../lean/ClassicalSchur/BlueprintS6.lean)
has four open obligations, the five-colour input, R₄(3) ≤ 60 and the
two split-count exclusions `exactlyFive` and `sixTo272`.

**PROVEN (Lean).** The [numerical bounds](../../lean/ClassicalSchur/SixClosure.lean)
include `schurNumber_six_lower`, giving 545 ≤ S(6). The theorem
`noFive_iff_schurNumber_le` proves both directions between S(5) ≤ 160
and the absence of a proper five-colouring through 161. The five-colour
bound itself remains an input.

**PROVEN (Lean), conditional on those open inputs.**
[`schurNumber_six_of_obligations`](../../lean/ClassicalSchur/SixClosure.lean)
combines the nine rows with the 545 construction. The [Comparator
challenge](../../lean/comparator/six/SchurSixChallenge.lean) states both
the implication and the unconditional equality. The implication, unique-row
theorem and lower bound are proved. The five-split minimum still allows
exactly five splits. Excluding that row and proving the equality remain open.

**PROVEN in Lean, conditional on S(5) ≤ 160 and two row exclusions.**
[`schurNumber_six_of_two_rows`](../../lean/ClassicalSchur/FourSplitClosure.lean)
uses no Ramsey premise and closes all seven rows through four splits
(`atMostThree`, `outside18`, `initial13`, `sevenPair`, `sevenLast`,
`signature905` and `otherSignatures`). Its only remaining row inputs are
`exactlyFive` and `sixTo272`. Both `five_le_mixedLabels_of_noFive` and
`schurNumber_six_of_two_rows` are included in the twelve
[Comparator targets](../../lean/comparator/six/closure.json).

**PROVEN (Lean), conditional on S(5) ≤ 160 and seven row exclusions.**
[`schurNumber_six_of_seven_rows`](../../lean/ClassicalSchur/SixClosure.lean)
uses no Ramsey premise. It takes the five listed exclusions with the
low endpoints forced, plus the exactly-five and six-to-272 exclusions
with 182 among the splits. The five listed exclusions are now supplied by
the proofs used in `schurNumber_six_of_two_rows`. The exactly-five and
six-to-272 exclusions remain open.

**PROVEN in Lean, conditional on S(5) ≤ 160 and six specialized row
exclusions.** [`schurNumber_six_of_rows_noFive`](../../lean/ClassicalSchur/SevenIsolatedColumns.lean)
supplies the `sevenPair` exclusion from S(5) ≤ 160 alone.
The [independent audit](../../docs/skeptic-SevenIsolatedColumns-2026-12-18.md)
checks the two supports and the passage to S(6).

**PROVEN in Lean, conditional on S(5) ≤ 160 and five row exclusions.**
[`schurNumber_six_of_five_rows`](../../lean/ClassicalSchur/SevenLastExclusion.lean)
also supplies `sevenLast`. Its two singleton rows `signature905` and
`otherSignatures` need only exclude representatives with w(364) = w(546).
The other inputs are `initial13`, `exactlyFive` and `sixTo272`.
This implication has no Ramsey premise. It is one of twelve
[Comparator targets](../../lean/comparator/six/closure.json).

**PROVEN (Lean), conditional on S(5) ≤ 160 and the six
specialized row exclusions.** Once those exclusions are supplied,
[`schurNumber_six_of_rows`](../../lean/ClassicalSchur/SixClosure.lean)
uses 62 only to handle the `sevenPair` group via
[`no_sevenPair_of_bounds`](../../lean/ClassicalSchur/SixClosure.lean).
Its only bound inputs are `NoFive` and `TriangleRamsey 4 62`.
The [four-colour theorem](../../lean-bounds/SchurBounds/TriangleRamseyFour62.lean)
supplies the second input.
The blueprint derives R₅(3) ≤ 307 from R₄(3) ≤ 60 for the remaining
`exactlyFive` and `sixTo272` row interfaces. The listed rows
`signature905` and `otherSignatures` are now excluded under `NoFive` alone.
[Comparator](../../lean/comparator/six/README.md) also checks
`schurNumber_six_of_bounds` with S(5) ≤ 160 directly.

## What would settle the question

| Obligation | Status | Evidence or missing step |
|---|---|---|
| Exhibit a proper six-colouring through 545 | **PROVEN** | Kernel-checked lower bound and axiom audit |
| Reduce the upper bound to length 546 | **PROVEN** | [Restriction and extension](../universal-obstruction/README.md). A colour missing a complementary pair on a proper 545-prefix can be appended. Count (273,273). |
| Exclude every proper word through 546 | **CONJECTURED** | Close every branch below with audited inputs, or give an independent universal obstruction. |
| Refute the proposed value | Open | A single verified proper word of length ≥546 suffices. Search continues for the longest possible word. No such witness is recorded here. |

## Exhaustive split by the number of mismatched pairs

For a putative word through 546 write L=w(546). A split is an index
x in 1…272 with w(x) ≠ w(546−x). The central split 182 is compulsory
by doubling. The cases below concern such a word, even if its
545-prefix resembles none of the known families.

**PROVEN.** [`ObstructionClosure546.unique_row`](../../lean/ClassicalSchur/ObstructionClosure546.lean)
puts every six-colouring of [1,546] in **exactly one** of the nine
rows below. This requires neither properness nor any Schur or Ramsey
bound. The support is the increasing list of actual split labels.
It has length at most 272. At length four, membership in the list
of 18 separates the outside row from five disjoint groups of sizes
13, 2, 1, 1 and 1. The other lengths have separate ranges.

`unique_word_row` gives the same partition for finite words of length 546.
For any length n ≥ 546, `unique_first546_row` classifies the first 546
sites. Their split pairs still sum to 546. Theorems `proper_first546` and
`proper_extendWord` transfer properness from the longer word to this
prefix and then to the natural-number formulation, including doubled
summands. These results use only the standard Lean axioms.

The theorem covers the row headings. For example, **all** five-split
words enter the five-split row before any computational filter.
`no_proper_of_row_exclusions` rules out a proper colouring through 546
once each row is excluded. Under the same nine exclusions,
`no_proper_long_word_of_row_exclusions` rules out every proper finite word
of length n ≥ 546. The subdivisions by grid assignment and signature and the
five-split computational filters require separate coverage proofs.

**PROVEN.** The two-exception graph theorem and its word-level bridge
exclude 0–2 splits without a Schur or Ramsey premise:
[`three_le_mixedLabels`](../../lean/ClassicalSchur/TwoExceptionBridge.lean).
The case of exactly three splits still needs the graph exclusions described
in the [Lean status](../five-split-strengthening/lean-status.md) to remove the
five-colour premise.

**PROVEN, conditional on S(5) ≤ 160.** The producer
[`no_atMostThree`](../../lean/ClassicalSchur/ObstructionClosureProducers546.lean)
excludes the row with at most three splits for every proper six-colouring
through 546. Under the same hypothesis, `no_outside18_of_noFive` excludes
the four-split row outside the listed 18 supports. The [degree argument](../../lean/ClassicalSchur/Reflection546NoFive.lean)
eliminates three of the 21 candidate supports without a Ramsey bound.
The [six witnesses](../../lean/ClassicalSchur/Reflection546NoFive.lean#L223-L232)
list the selected sites, multiplier and marked residues for each orientation.
By `remaining_rows_of_noFive`, a proper colouring must occupy one of the
five listed four-split groups or have at least five splits. With exactly
four splits, [`four_pair_low_endpoint18_of_noFive`](../../lean/ClassicalSchur/Reflection546Force.lean)
also forces the three low endpoints other than 182 to have colour L.

**PROVEN in Lean, conditional on S(5) ≤ 160.** All five listed four-split
groups are now excluded under `NoFive` alone:
[`no_sevenPair_of_noFive`](../../lean/ClassicalSchur/SevenIsolatedColumns.lean),
[`no_sevenLast_of_noFive`](../../lean/ClassicalSchur/SevenLastExclusion.lean),
[`no_initial13_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean),
[`no_signature905_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean) and
[`no_otherSignatures_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean).
The earlier [proof with R₄(3) ≤ 62](../../lean/ClassicalSchur/SevenFullExclusions.lean)
and [centre recolouring](../../lean/ClassicalSchur/CentreNormalization546.lean)
remain available. Together these give
[`five_le_mixedLabels_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean):
every proper six-colouring through 546 has at least five split pairs.

| Branch | Status and dependencies | What remains |
|---|---|---|
| 0–3 splits | **PROVEN.** Lean excludes 0–2 splits without external bounds. **PROVEN, conditional on S(5) ≤ 160.** Lean also excludes three splits. **EMPIRICALLY VERIFIED, conditional on the graph checks, without S(5).** The [independent calculation](../five-split-strengthening/README.md) excludes at most three splits. | Certify the remaining graph exclusions for the unconditional four-split bound. |
| Exactly 4, outside the 18 supports | **PROVEN in Lean, conditional on S(5) ≤ 160.** The Lean producer rules out this row. | Discharge S(5) ≤ 160. |
| Exactly 4, thirteen of the 18 supports | **PROVEN in Lean, conditional on S(5) ≤ 160.** [`Initial13Exclusion.no_initial13_of_noFive`](../../lean/ClassicalSchur/Initial13Exclusion.lean) and [`BlueprintS6.no_initial13_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean) exclude all 13 supports without a Ramsey bound. | Discharge S(5) ≤ 160. |
| Exactly 4, (14,182,196,231) or (56,105,182,238) | **PROVEN in Lean, conditional on S(5) ≤ 160.** [Both exclusions](../../lean/ClassicalSchur/SevenIsolatedColumns.lean) hold for every subset of the displayed supports. The [331-site graph bound](../../lean/ClassicalSchur/IsolatedTriples.lean#L439) permits at most 15 period residues, hence [315 marked sites in every translate](../../docs/skeptic-Releases-and-periodic-marks-2026-12-19.md#periodic-marks). Each support needs 16 residues and 336 sites. | Discharge S(5) ≤ 160. |
| Exactly 4, (56,182,231,238) | **PROVEN in Lean, conditional on S(5) ≤ 160.** [Pullbacks 23 and 29](../../lean/ClassicalSchur/SevenLastEndpoints.lean) force the high colours to agree. The [counting proof](../../lean/ClassicalSchur/SevenLastCapacity.lean) then [excludes every subset](../../lean/ClassicalSchur/SevenLastExclusion.lean) of this support. | Discharge S(5) ≤ 160. |
| Exactly 4, (65,182,234,247) | **PROVEN in Lean, conditional on S(5) ≤ 160.** [`Signature905Exclusion.no_signature905_of_noFive`](../../lean/ClassicalSchur/Signature905Exclusion.lean) and [`BlueprintS6.no_signature905_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean) exclude this support without a Ramsey bound. | Discharge S(5) ≤ 160. |
| Exactly 4, (26,182,195,208) | **PROVEN in Lean, conditional on S(5) ≤ 160.** [`OtherSignaturesExclusion.no_otherSignatures_of_noFive`](../../lean/ClassicalSchur/OtherSignaturesExclusion.lean) and [`BlueprintS6.no_otherSignatures_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean) exclude this support without a Ramsey bound. | Discharge S(5) ≤ 160. |
| Exactly 5 | **EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the internal finite reductions.** A later bounded-grid check retains **1,019 representative terminal vectors on 866 supports**, without external R₄. All 1,019 [map to excluded graph cases](../five-split-bridge/README.md). The separate all-placement route above uses the weaker S(5) ≤ 161 input. | Open in the internal Lean development. Certify the graph exclusions and their coverage. |
| 6–272 splits | Open | The [projection bounds](../universal-obstruction/projection-182.md) constrain both choices of the special colours. Neither branch has a complete exclusion. |

## Terminal saturation and ordered representatives

**PROVEN in Lean.** The [weighted reduction](terminal-saturation.md)
produces a proper word with at least 25 sites of the colour of 546 and
at least 24 splits from any proper six-colouring through 546. This uses
neither a five-colour bound nor a Ramsey bound. Terminal saturation
preserves every original split. Ordering the other colours retains all
terminal sites and the splits they force. This reasoning changes the
representative and does not exclude any original row by itself.

**PROVEN in Lean, conditional on the exclusion of `Large`.** The
[two-insertion refinement](two-insertions.md) gives a separate route
to S(6) = 545 via [`schurNumber_six_of_two`](../../lean/ClassicalSchur/TerminalTwo546.lean).
Its hypothesis `Small` is now proved, which gives
[`schurNumber_six_of_large`](../../lean/ClassicalSchur/TerminalNoSmall546.lean).

Here an ordered representative satisfies `TerminalClosure546.Normal`. The
terminal class is saturated and the other five colours are ordered by label.

| Obligation | Ordered representative to exclude | Additional hypothesis | Status |
|---|---|---|---|
| `Large` | ≥26 terminal sites and ≥25 splits | None | Open |
| `Small` | 25 terminal sites and ≥24 splits | Every proper word through 546 has 25 terminal sites and each below 546 is blocked in all five other colours | **PROVEN in Lean.** [Certificate](small-certificate/README.md), 23 December 2026 |

**EMPIRICALLY VERIFIED, conditional on the finite checks and paper argument.**
The [rotation reduction](fixed-support-census/rotations/README.md) takes a
proper word with at most six splits to a representative with at least 75
terminal sites, including 546, retaining its original terminal sites and
split labels. It does not require a five-colour or Ramsey input.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160.** The
[fixed-support census](fixed-support-census/README.md) leaves 1,075 candidate
rows with four earlier terminal sites after terminal-only insertions at
fixed split support. The counts for six through nine splits are 597, 394,
76 and 8. At least ten splits force a representative with at least five
earlier terminal sites. The retained rows satisfy necessary tests.

**PROVEN (hand argument).** The [minimum-split projection](minimum-split-projection.md)
reduces the five-colour complement problem for a fixed terminal set at its
forced split lower bound to 273 or 274 colour variables. Bounded runs on
six explicit terminal sets returned UNKNOWN.

**PROVEN in Lean, conditional on `NoFive`.** The
[folded projection](shared-fold-projection.md) forces a high terminal
triple summing to 1092 in the even or multiples-of-3 progression if
there are no low terminal sites or nonterminal splits in that progression.
This excludes 80 explicit maximal terminal sets of size 183 at their
forced split lower bound. The same note records checked shared-core
assignments on multiples of 3 and 6, bounded even-core searches, and
folded constraints on two fixed terminal sets. `Large` remains open.

**PROVEN in Lean.** When neither 182 nor 364 is terminal, the number of
splits is at least the number of terminal sites; this strengthens the
`Large` split bound to 26 in that subcase.

**PROVEN in Lean.** A parity count gives at least four odd and four even
terminal sites when the saturated terminal class has at most 26 sites. These
restrictions leave `Large` open; their proofs and a terminal-only
counterexample are in the
[large-branch notes](large-branch.md).

**PROVEN in Lean.** Every proper colouring through 546 uses at least five
colours in each scaled prefix {d, 2d, …, 65d} for positive integer d with
65d ≤ 546. If the terminal
colour is absent, all five other colours occur there. This is unconditional
and leaves `Large` open; the [large-branch notes](large-branch.md#a-constraint-using-the-other-five-colours)
give an application.

**PROVEN in Lean.** For a saturated terminal class of size 26 in a proper
word whose only member in [274,545] is 544, at most 10 members lie in [1,136]. The
[coverage count](one-high-544.md) excludes the other subcases; it does not
exclude all such sets or close `Large`.

**EMPIRICALLY VERIFIED, conditional on the finite certificate and its
encoding.** If 544 is the sole terminal site in [274,545], the saturated
terminal set is the [138-site example](high-site-sharpness.md). The checked
certificate excludes all sizes through 137, and an elementary argument
forces that unique set at the only remaining size. With the additional
open input `NoFive`, this excludes the 544 case for proper six-colourings;
see the [details and certificate](one-high-544.md#complete-terminal-set-classification-at-high-site-544).
The other `Large` cases remain open.

**EMPIRICALLY VERIFIED, conditional on the finite certificates and their
encoding.** A saturated sum-free terminal set of size at most 26 cannot
have 540, 542, or 543 as its sole member in [274,545]. These are three
specific cases from a bounded pilot; sites whose searches timed out remain
unknown. Reproducible evidence is in the
[certificate record](high544-certificate/README.md).

**PROVEN in Lean, conditional on `NoFive`.** Every proper six-colouring
through 546 has an even terminal site at most 322. More generally each of
the prefixes d, 2d, …, 161d for d = 1, 2, 3 contains a terminal site; see
the [large-branch notes](large-branch.md#a-constraint-using-the-other-five-colours).
`NoFive` remains an open Lean input, and this restriction does not close
`Large`.

**PROVEN in Lean, conditional on `Large`.** The hypothesis in the
second row then holds for every proper word, even without ordering.
Only the exclusion of `Large` remains open.

## Restrictions across rows

**PROVEN, conditional on S(5) ≤ 160.** In each of the five listed
four-split groups, the smaller endpoints of the three split pairs with
labels other than 182 have colour L. The same restriction applies to any
proper word with exactly four splits. See [`listed_row_low_endpoint18` and `four_pair_low_endpoint18_of_noFive`](../../lean/ClassicalSchur/Reflection546Force.lean)
and the [independent review](../../docs/skeptic-universal-obstruction-2026-12-17.md).

**PROVEN (Lean), conditional on S(5) ≤ 160.** [PR #2](https://github.com/mysticflounder/schur-numbers-research/pull/2)
derives the 18-support reduction and low-endpoint restriction without
R₅(3) ≤ 307. See the [review of PR #2](../../docs/skeptic-pr-2-four-splits-2026-12-18.md).

**PROVEN.** Every site of colour L below 546 in a proper word belongs to a
split pair. [`endpoint_colour_is_mixed`](../../lean/ClassicalSchur/Reflection546Force.lean#L15)

**PROVEN (Lean), conditional on w(182) ≠ L and w(364) ≠ L.**
At least [16 of the labels 1,…,90 are deficient](../../lean/ClassicalSchur/DestinationProjection182.lean).
The rainbow column count plus the split count is [at least 17](../../lean/ClassicalSchur/RainbowColumns182.lean#L75) and
[at least 18 if label 91 splits](../../lean/ClassicalSchur/RainbowColumns182.lean#L92).

**PROVEN (Lean), conditional on the listed support and the low-endpoint
condition.** For a proper word with support (26,156,182,208),
(52,130,182,234) or (78,104,182,260), suppose each split label other than
182 has colour L at its smaller endpoint.
[`one_column_restriction`](../../lean/ClassicalSchur/RainbowColumns182.lean#L140)
gives w(182) ≠ L, w(364) ≠ L and at least 15 rainbow columns.

**EMPIRICALLY VERIFIED, conditional on the same branch and the internal
intersection certificates.** The [projection calculation](../universal-obstruction/projection-182.md)
raises the minimum to 18 noncentral deficiencies. With the additional
four- and five-point and placement checks, it raises the minimum to 19
through 16 splits. The full calculation still needs independent review.

**EMPIRICALLY VERIFIED, conditional on the internal diagonal rule and
finite census.** Exactly five even deficient sign pairs force at least
14 odd deficiencies, counting 91 once. Thus there are at least 19 total
deficiencies and at least 18 noncentral ones. The internal check excludes
all 12,498 recorded assignments at odd budget 13.

**EMPIRICALLY VERIFIED, conditional on the four-majority
projection, the diagonal rule and finite checks.** When one of 182 and
364 has colour L, at least nine noncentral deficiencies are necessary.
The uniform intersection test excludes seven and the fourth-class
anchor count excludes eight, with no split budget.

**EMPIRICALLY VERIFIED, conditional on the projection, two-good,
diagonal and five-residue rules and finite checks.** The census assumes
w(546) ∈ {w(182), w(364)} and takes signed good classes on the labels
1,…,90, excluding 0 and 91. At nine noncentral deficiencies including
at most three odd labels,
the [four-label census](../universal-obstruction/nine-deficiencies/README.md)
excludes all 48 eleven-site shapes. A translated pair with exactly four
available labels therefore has at most ten sites in its intersection.

**EMPIRICALLY VERIFIED, conditional on the same rules and the five-label
census.** This is the public first-pass snapshot from 18 December 2026.
At nine noncentral deficiencies with at most three odd and
exactly five available labels, the
[five-label ledger](../universal-obstruction/nine-deficiencies/README.md#five-available-labels)
accounts for **1,236 of 1,317** eleven-site shapes. The diagonal and
coset tests cover 57, the projected pilot 39, the projected first
pass 1,094, exact-deficiency retries three and ordinary lifts 55.
Twelve pilot keys also have lift exclusions. All 66 order-26 shapes
are covered. The [81 open keys](../universal-obstruction/nine-deficiencies/five-open-81.keys)
comprise five pilot cases and 76 first-pass cases. The seven-label
test removes 50 assignments on 40 of these keys. All 81 retain
assignments. [Replay instructions](../universal-obstruction/nine-deficiencies/README.md#ledger-replay)

**EMPIRICALLY VERIFIED, conditional on the same rules, the census and
earlier finite checks.** A [20 December resumed replay](../universal-obstruction/nine-deficiencies/resume-20261220/README.md)
checked 44 additional exclusions, covering 1,572 census words. Combined
with the earlier 1,236, this gives 1,280 of 1,317 shapes; 37 shapes with
17,264 words remain unknown. The new proof archive is not publicly
distributed here, so the included receipts alone do not permit independent
replay. The full row and the S(6) upper bound remain open.

**PROVEN (Lean), conditional on a proper word through 546 in the
four-majority branch and nonspecial colours A,B.** The
[marker theorem](../../lean/ClassicalSchur/ProjectionMarkers182.lean)
chooses one marker per sign pair, witnessed by a lift of either
sign. On a deficient representative in 1,…,90, the marker lies
outside A,B precisely when
that label is available. The remaining [projection constraints](../universal-obstruction/nine-deficiencies/projection-formulas.md)
also require the compatible census word and the projection rules.

**PROVEN (Lean), conditional on the seven palettes, special sites and
two majorities.** The [seven-label theorem](../../lean/ClassicalSchur/SevenRestrictedMultiples.lean)
excludes a proper partial colouring for any step. Only multiples 2
and 9 require a majority. The [census comparison](../universal-obstruction/nine-deficiencies/seven-labels.md)
counts individual assignment exclusions separately.

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
two-good, five-residue, diagonal and eleven-site rules and the finite
checks.** With at most six available noncentral labels, at most three
odd, each site in an eleven-site translated intersection has at most
seven good neighbours. The [block and lift checks](../universal-obstruction/nine-deficiencies/six-cross.md)
count step 91 as exceptional. Configurations satisfying this degree
bound remain open. The [six-label pilot](../universal-obstruction/nine-deficiencies/README.md#six-available-labels)
left all seven displacement cases unresolved.

**PROVEN (Lean), conditional on w(182) = L or w(364) = L.**
Any eleven distinct sites in translates of two distinct majority classes
have [at least 22 exceptional edges](../../lean/ClassicalSchur/ElevenProjection182.lean)
when they lie in the intersection. The proof derives the local graph
rules from properness. Step 91 always counts. Every other exceptional
edge has an available deficient label. The [abstract graph rules](../../lean/ClassicalSchur/ElevenExceptionalEdges.lean)
permit equality.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and
the joint and blocker checks.** For four splits the edge test
excludes (26,156,182,208), (52,130,182,234) and (78,104,182,260)
among the initial thirteen without using R₄.

**PROVEN (Lean), conditional on S(5) ≤ 160.** If the terminal colour
occurs exactly twice, its earlier site x is a multiple of six at most 161.
See [`terminal_step_dvd_and_bound`](../../lean/ClassicalSchur/SparseTerminalRuns.lean).

**PROVEN (Lean), conditional on S(5) ≤ 160 and R₄(3) ≤ 60.** In this
two-site case at least **17 pairs split**. The [direct theorem](../../lean/ClassicalSchur/SparseTerminalSeventeen.lean)
takes 6 ∣ x as a premise. Its corollary uses S(5) ≤ 160 only to obtain
that divisibility. The [signed-neighbour argument](../universal-obstruction/terminal-seventeen.md)
rules out equality in the [sixteen-split bound](../universal-obstruction/terminal-sixteen.md)
and includes every possible x that divides 546. It needs no smaller
Schur bounds.

**PROVEN (Lean), conditional on the same two bounds.** With at most 16
splits, [two different split labels](../../lean/ClassicalSchur/SparseTerminalSeventeen.lean)
must have an endpoint of colour L below 546. At least one such endpoint
lies in [1,161]. Cases with three or more occurrences of L, including
546, remain open in general.

**PROVEN (Lean), conditional on R₄(3) ≤ 60.** In the two-site case
with x ∤ 546, the [prefix palette bound](../../lean/ClassicalSchur/SparseTerminalRuns.lean)
gives at least 12 splits plus the number of distinct colours before x.

## Five-split coverage

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160
and the internal finite reductions.** After later terminal, propagation,
paired-repair and bounded-grid tests, the wider run retains 2,727
endpoint partitions on 1,019 representative terminal vectors across 866
supports. Existence of a five-split word forces existence of a suitable
six-terminal representative; this does not assert that every such word
has exactly six terminal sites. The full stronger panel and certification
remain open. The tables below record earlier stages of the search.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, the finite checks
and the additional inputs shown.** After the first row the count
concerns representatives. For any realizable support choose a word
with the most sites of colour w(546) on that support. This can
change the terminal vector while preserving the split labels.

| Necessary test | Additional inputs, cumulative | Supports | Support–terminal vectors |
|---|---|---:|---:|
| Joint pullbacks | None | 7,865 | 42,774 |
| Maximal terminal class | None | 7,865 | 18,214 |
| Block collapse outside 18 | R₅(3) ≤ 307 | 7,862 | 17,751 |
| Five-colour marks | Same | 6,905 | 14,868 |
| Matched neighbourhoods | R₄(3) ≤ 62 | 6,870 | 14,802 |
| Matched neighbourhoods | R₄(3) ≤ 60 | 6,797 | 14,259 |
| Block all collapses and test marks | All four-split exclusions | 6,765 | 13,294 |

The joint triangle test
continues the two runs below separately, under their respective inputs.

| Triangle refinement | Input supports | Supports | Support–terminal vectors |
|---|---:|---:|---:|
| Five-colour marks only | 6,905 | 6,810 | 14,771 |
| Full four-split exclusions and R₄(3) ≤ 60 | 6,765 | 6,711 | 13,233 |
| Coset traversals without R₄ | 6,810 | 6,788 | 14,734 |
| Coset traversals with full exclusions | 6,711 | 6,670 | 13,078 |

**EMPIRICALLY VERIFIED, conditional on the respective inputs above.**
The all-word check
retains 34,962 vectors without R₄ and 29,355 with the full exclusions
before choosing representatives. With exactly three terminal sites
only five vectors remain without R₄, all on multiples of 13. Four
remain with the stronger inputs.

**EMPIRICALLY VERIFIED, conditional on the corresponding preceding
inputs.** The edge test
continues the all-word runs. With three terminal sites, the stronger
run leaves only splits 78,104,143,182,195 with terminal sites 78,195,546.

| Edge choices | Supports | Representatives | All vectors | Three terminal sites |
|---|---:|---:|---:|---:|
| Without R₄ | 6,779 | 14,711 | 34,852 | 2 |
| Full exclusions | 6,661 | 13,061 | 29,278 | 1 |

The five-split check compares the matrix with replay data to verify the
counts, nesting of keys and unchanged orientation masks.

A [separate check](../five-splits-546/README.md) examines the last
three-site vector above and links to a proposed exclusion of the full
five-split row. It begins with 7,871 supports and 43,255 terminal
vectors under its own tests; these counts are not the later representative
baseline above. Independent replays have checked its coverage and graph
exclusions, subject to the shared reductions and mark data noted above.

## Earlier four-split assignments with the Ramsey input

**EMPIRICALLY VERIFIED, conditional on the grid signatures and overlap
reduction.** A second enumeration
agreed on the full profile sets for all 20 inputs. Certification remains open.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160,
R₄(3) ≤ 60 and the finite reductions above.** The last two supports
lie on the multiples of 13. A signature describes which triples in
a row of 42 sites are forbidden monochromatic triangles under the
internal difference labelling. Counts refer to assignments on the
internal grid. A fit only satisfies the relaxed row constraints.
A work limit leaves the answer unknown. Both stay in the open count.

| Signature | Before this replay | Excluded in replay | Relaxed fit | Work limit | Open |
|---|---:|---:|---:|---:|---:|
| 905 | 13 | 13 | 0 | 0 | 0 |
| 3109 | 14 | 14 | 0 | 0 | 0 |
| 3237 | 58 | 58 | 0 | 0 | 0 |
| **Total** | **85** | **85** | **0** | **0** | **0** |

The price-12 replay
starts from the placement pass.
It reduced 1,093 assignments to 85 inputs,
including 17 relaxed fits and 68 work-limit cases.
The first swap replay
excluded 78 and reached the visit limit on seven. The table reports the full
retry on all 85.
The other row order
also excluded all 85. The two runs share the solver and the tables.
Neither independently certifies the completeness of the other.

## Other routes to a universal obstruction

These conditions overlap the main branches. Their counts cannot be
added to the exclusions in the split table. See also the related
[edit bound for length 545](../edit-bound-545/README.md).

| Route | Established part | Missing step |
|---|---|---|
| Fixed-site changes | **PROVEN in Lean.** Any completion of a tracked pattern differs from every proper target through 546 on [at least 60 fixed sites](../edit-bound-545/README.md), even after relabelling. All 138 pattern and terminal-colour cases are covered. | This does not classify proper 545-words or exclude targets making 60 or more changes. |
| Split records at length 545 | **PROVEN (Lean).** For proper completions of the 23 patterns, the [split labels and ordered endpoint colours](../edit-bound-545/split-endpoints.md) up to a single permutation determine the pattern. At most six modular sums disappear between two such completions with the same record. This bound is sharp. | A general proper prefix need not be known to complete a tracked pattern. The separate high-endpoint colour bound applies to every proper prefix of length 545 but gives no contradiction by itself. |
| Unit images of the 23 locked patterns | **PROVEN (Lean).** [Every proper image](../edit-bound-545/unit-images.md) is a tracked completion up to renaming, even when the source is improper. The 60-edit lower bound applies on the destination’s fixed sites. All five nine-pair tests survive without properness. | This closes no additional split row. A proper word outside these families would stay outside under every unit giving a proper image. |
| Feasible unit multipliers | **PROVEN (Lean).** Among 3,312 pattern and unit pairs, [296 admit a proper image](../edit-bound-545/unit-images.md#counting-which-pattern-and-unit-pairs-are-possible). For 284 a single completion is proper before and after multiplication. All 12 extra pairs come from pattern 4. | Each pair can use a different word. These counts leave words outside the tracked families open. |
| Proper images of a fixed tracked word | **PROVEN (Lean).** [All counts from 1 to 10 and also 12](../edit-bound-545/unit-images.md#which-counts-actually-occur) occur for proper sources. Distinct good residues give distinct partitions up to renaming. Allowing an improper source adds 0. Even one tracked image rules out 11. | Existence of a proper word outside all 23 families remains open. |
| Changes in three source colours | **PROVEN in Lean.** For any completion of one of the 23 patterns and every relabelling, [the colour at 546 loses at least 27 fixed sites, a second colour at least 12 and a third at least 5](../edit-bound-545/source-profile.md). These losses count toward the 60 fixed-site edits. | Extend the restriction to proper 545-prefixes outside the tracked patterns. |
| Frozen source colours | **PROVEN in Lean.** If every fixed site whose source colour lies outside R keeps its colour, [the colour at 546 and both colours of every fixed-site edit belong to R](../edit-bound-545/source-profile.md#freezing-some-colours). Thus at least three colours must be released. | This permits new occurrences of frozen colours at free sites and leaves four-colour releases open. |
| Releasing all old sites of selected colours | **PROVEN in Lean.** For a proper tracked source, freeze all old sites outside a nonempty palette R. One endpoint in R suffices. [Test every inclusion-maximal transfer](../edit-bound-545/release.md) into frozen colours and colour the remaining sites within R. Transfers avoid fixed pins. | The residual colouring problems remain open. A largest transfer can miss a repair. **EMPIRICALLY VERIFIED.** A [six-site example](../edit-bound-545/release.md#fixed-label-edit-bounds) shows that forcing a maximal transfer can lose a repair within a fixed-endpoint, fixed-label old-site edit radius. |
| A unique crossing into a frozen colour | **PROVEN in Lean.** For a proper tracked source, a [unique crossing to a given frozen colour](../edit-bound-545/release.md#forcing-one-crossing) may be required with any chosen released endpoint. For 0134 this reduces the test to site 395 in colour 5 when that is the unique crossing to 5. | Check uniqueness for the source and decide that branch. |
| Identifying a pattern from release counts | **PROVEN in Lean, conditional on membership in the tracked family.** For a proper source the [five mask counts and the change to 5 at site 395](../edit-bound-545/release.md#what-five-mask-counts-determine) force pattern 4. The crossing at 395 for mask 0134 and seven possible transfers to 1 for mask 2345 also determine the relabelling. | These observations alone do not certify membership or identify a particular word. |
| Mask 2345 across aligned pattern-4 completions | **PROVEN in Lean.** Every proper completion with 0, 1 mapped to pattern colours 2, 0 has at most three maximal transfer sets. One source attains three. A repair exists for some such source precisely when [one of D₀, D₃, D₅](../edit-bound-545/release.md#three-tests-for-the-whole-aligned-family) has a residual four-colouring. | The tests have 361, 359 and 360 sites. All are open. Other patterns and untracked words require separate arguments. |
| Mask 2345 at the count threshold | **PROVEN in Lean, conditional on that alignment.** With 375 released sites and at most 15 distinct candidate sites, [all 15 move together](../edit-bound-545/release.md#when-every-candidate-can-move-together). One 361-site problem suffices per word. | **EMPIRICALLY VERIFIED.** [All three choices D₀, D₁, D₂](../edit-bound-545/release_2345.py) occur even with the same mask counts and the same directed crossings for 2345. |
| Four-colour releases of one synthetic word | **EMPIRICALLY VERIFIED.** A [replay on a Lean-checked example](../edit-bound-545/release.md#a-reproducible-example) finds 28 maximal site sets over 15 masks. Keeping only largest sets loses ten. | This enumeration supplies no exclusion through 546. |
| Changes in four source colours | **EMPIRICALLY VERIFIED.** Under any colour permutation, at least four source colours must each lose at least four fixed sites. The [loss-set check](../edit-bound-545/source-losses.md) covers all 460 choices with checked LRAT proofs. | Certify the finite premise in Lean. The patterns need not cover every 545-prefix. |
| Limit of the loss-set test | **PROVEN.** [Lean](../../lean/ClassicalSchur/SourceLossCeiling545.lean) rules out a uniform threshold above four for this test using pattern 3. | A higher edit bound needs another argument. The partial colouring supplies no extension to 546. |
| Six direct pairs | **EMPIRICALLY VERIFIED.** [Family checks](../edit-bound-545/README.md) and separate sample checks | Prove every colour has a pair summing to 546 on every proper 545-word. Restriction to [216,330] is optional. |
| Five colours with one common gap | **PROVEN.** FiveWitness proves nonextension from the witnesses. | Prove the witnesses exist universally. Task 3 allows separate blockers. |
| Prefix forcing | **PROVEN in Lean.** For all 23 patterns under every colour permutation, [at least 1, 2, 3, 4 and 5 fixed sites change](../edit-bound-545/prefix.md) by positions 100, 178, 210, 255 and 272 respectively. Each bound uses just the pins through that position. | The counts overlap with the 60. Prefixes outside these patterns remain open. |
| First-98 replay | **EMPIRICALLY VERIFIED.** A [separate computational replay](../edit-bound-545/first98/README.md) excludes extension through 546 for 20 merged masks binding all 23 patterns by site 98, under any global palette alignment. | This is not a Lean proof. Coverage of an archived 545-word census is finite and does not establish coverage of all possible words. |
| Sparse 29-pin obstruction | **PROVEN in Lean.** [One explicit set of 29 pins](../edit-bound-545/prefix.md#first-98-sites-and-a-sparse-obstruction) excludes a proper six-colouring through 537 or any longer interval, under any global palette permutation. | Other pin patterns remain open; neither `Large` nor S(6) is closed. |
| Task 5, the split at 286 | **PROVEN in Lean.** The [six branches](../../lean/ClassicalSchur/Product2517Certificate.lean) exclude extension given product 2517’s 140 pins through 158. | [Pattern 23 leaves sites 81 and 138 free](../edit-bound-545/prefix.md#what-the-older-158-site-example-checks). The all-pattern proof above uses its actual pins. |
| Projection modulo 182 | **PROVEN, conditional on w(182) ≠ L and w(364) ≠ L.** [`Translated182.sixteen_le_deficient`](../../lean/ClassicalSchur/DestinationProjection182.lean#L29) gives at least sixteen deficient labels among 1…90 in a proper word through 546. Lean derives the four-colour bound of 66 used in the proof. See the [independent review](../../docs/skeptic-universal-obstruction-2026-12-17.md). | Derive a contradiction from the deficiency restrictions. |

## Proof dependencies and checks

The [centre and sevenLast audit](../../docs/skeptic-Centre-and-sevenLast-2026-12-19.md)
checks the terminal recolouring, the three multiples-of-seven supports
and the two stages of the four-split replay.

The [early changes audit](../../docs/skeptic-Early-pins-2026-12-19.md)
checks the 23 prefix trees, 493 supports and the scope of the split at 286.

The [19 December audit](../../docs/skeptic-Releases-and-periodic-marks-2026-12-19.md)
checks the two release reductions, transfer counts and periodic bound.
The [generated blueprint snapshot](../../docs/live-blueprint.md) records the
proof spine at its capture time. The current [Lean blueprint](../../lean/ClassicalSchur/BlueprintS6.lean)
has four open inputs, as listed above.

The [18 December survey](../../docs/proof-strengthening-survey-2026-12-18.md)
describes an earlier checkout. For the current status of its D3 and D4
see the [whole-library audit](../../lean/comparator/six/Audit.lean)
and the two conditional closure theorems above. The general
[fixed-pair lemma](../../lean/ClassicalSchur/ColouringRules.lean#L357)
and [seventeen-split proof](../../lean/ClassicalSchur/SparseTerminalSeventeen.lean)
are also in the public library.

* S(5) ≤ 160 remains an explicit premise. The Lean inventory distinguishes
  builds under the pinned project toolchain from standalone checks.
* **PROVEN in Lean.** [Golomb and Baumert, §6](https://doi.org/10.1145/321296.321300)
  established S(4) = 44. The [compact proof](../../lean-bounds/SchurBounds/SchurFourCompact.lean)
  checks both the colouring through 44 and the exclusion at 45.
* The [Tatarević preprint](https://arxiv.org/abs/2610.36648v2)
  and [accompanying repository](https://github.com/milostatarevic/r3333-upper-bound)
  report R₄(3) ≤ 60. The computation has not been independently
  audited here. The separate Ramsey matrix
  tracks work to discharge this dependence. The older matched-neighbourhood
  route retains three supports with just 62; the later internal
  listed-support and common-colour checks give the five-split minimum
  above without an external Ramsey input, conditional on S(5) ≤ 160 and
  their finite checks.

The coverage check concerns the branch definitions and support lists.
The four-split table check compares the matrix with the merged replay
results and retained assignments. It checks the arithmetic, unique keys,
verdict counts and the digest of the retained file. It does not certify
the underlying exclusions.

## Key to the numbered proof tasks

| Task | Subject |
|---|---|
| 1–2 | Projection modulo 182 and the earlier seven-deficiency count |
| 3 | Independent blockers for individual colours |
| 5 | Checking propagation certificates |
| 15 | Column count for multiples of 7 and the [Lean exclusions of the two corresponding supports](../../lean/ClassicalSchur/SevenFullExclusions.lean) under `NoFive` and `TriangleRamsey 4 62` |
| 16 | Certificates for the remaining finite exclusions |
| 17 | Charging after translation and classifying equality |
| 18 | Larger rows in the 42-cycle |
| 19 | Independent swaps |
| 20 | Five-split supports |
| 21 | Maximal terminal colour classes and triangle marks |
| 22 | Rigidity of the folded projection |
| 24 | Edge choices in the 42-cycle |
| 33 | [Lean restriction on the low endpoints](../../lean/ClassicalSchur/Reflection546Force.lean) in each listed four-split group under `NoFive` |
| 62 | [Lean bound of sixteen noncentral deficient labels](../../lean/ClassicalSchur/DestinationProjection182.lean#L29) when both 182 and 364 avoid L |

