# Survey of the large terminal branch, 21 December 2026

This note records the first mapping pass of a workflow aimed at
`TerminalTwo546.Large` in [`TerminalTwo546`](../../lean/ClassicalSchur/TerminalTwo546.lean).
Four lanes read the existing results and ran bounded checks, then an
adversarial triage pass re-checked their claims and ranked routes. Nothing
here is adversarially audited beyond that triage. New computations are
EMPIRICALLY VERIFIED within the stated scope, and new arguments are
CONJECTURED. No claim in this note is PROVEN unless it cites an existing Lean
declaration. `Large`, `Small` and the upper bound on S(6) remain open.

## Where `Large` sits

**PROVEN in Lean.** `schurNumber_six_of_two` derives S(6) = 545 from `Small`
and `Large`. `grow_small`, `grow24` and `escape` turn every proper word through
546 with at most 24 terminal sites, or with exactly 25 and not `Rigid`, into a
proper word with exactly 26 terminal sites. `no_large` then applies.
`terminal_card_le_splits` shows that the split hypothesis of `Large` follows
from 26 ≤ |terminal d|.

**CONJECTURED (direct reading of these statements).** From a proper word
through 546 these theorems produce either a proper `Normal` word with at least
26 terminal sites, which `Large` excludes, or the situation in which every
proper word through 546 has exactly 25 terminal sites and is `Rigid`, which
`Small` excludes. Conversely, S(6) = 545 implies `Large`, since
`Large` concludes `False` from a proper word through 546. `Large` is not on the
current kernel spine of `schurNumber_six`.

## Small maximal sum-free sets containing 546

**EMPIRICALLY VERIFIED.** For each size 33–67, 77–84, 86, 87, 89, 91, 93,
95–113, 116 and 205 there is an inclusion-maximal sum-free subset of [1,546]
containing 546, with doubled summands included. The 69 sets are in
[`large-branch-witnesses546.json`](large-branch-witnesses546.json). Run
[`check-large-branch-witnesses.py`](check-large-branch-witnesses.py) to check
them; a second, separately written brute-force checker also accepted all 69.
The smallest previously recorded size was 51
([`check_large_terminal_witness.py`](check_large_terminal_witness.py)). The
smallest set found here has 33 sites:

    [16,31] ∪ {63} ∪ {66 + 32j : 0 ≤ j ≤ 15},

so its largest member is 66 + 32·15 = 546. It avoids 182 and 364 and has eight
sites in [274,545]. A 38-site set found earlier in this pass contains 182:

    {25..44} ∪ {89, 111, 135, 159, 181, 182, 249, 272, 296, 320, 386, 388, 410, 433, 434, 500, 524, 546}.

Every listed set also meets the three terminal hits implied by `NoFive`: a
member at most 161, an even member at most 322 and a multiple of 3 at most 483.

**CONJECTURED.** No argument that uses only sum-freeness, saturation, size and
those three hits can exclude any of these sizes from `Large`. Among sizes 26–32
no witness is known, and these sizes are the remaining low window for
terminal-only reasoning. Two sweeps of about 48,000 interval-and-progression
seeds reached a minimum of 33 sites. With the sites in [100,546] pinned to the
33-site set, Kissat found no maximal set of at most 32 sites, while the
control with at most 33 sites was SAT.

**EMPIRICALLY VERIFIED** (exhaustive search for n ≤ 44 and n = 46, 47;
solver-only lower bounds for n = 45 and 48 ≤ n ≤ 67). Let m(n) be the least size of an inclusion-maximal
sum-free subset of [1,n] containing n. For n = 3–67:

    n : 3-5 6-9 10-15 16-22 23-28 29-36 37-45 46 47 48-57 58 59 60-67
    m :  2   3    4     5     6     7     8    9  8   9   10  9   10

m is not monotone: m(46) = 9 > m(47) = 8 by exhaustive enumeration. A checked
17-site set gives m(161) ≤ 17. **HEURISTIC.** A fit m(n) ≈ 1.25√n predicts
m(546) of about 27–31, while the seed family above has its minimum near 33.
Neither reading settles whether sizes 26–32 occur at 546.

## The known 545-words, read against the terminal structure

**EMPIRICALLY VERIFIED** on the 149,175 distinct words in
[`all-545-words.txt`](../all-545-words.txt) and
[`all-545-words-2.txt`](../all-545-words-2.txt), each rechecked as proper.

- For a colour j let P_j count the pairs {x, 546−x}, x ≤ 272, with both members
  coloured j, plus one if 273 has colour j. Then Σ_j P_j + s = 273, where s is
  the number of splits about 546. The minimum over colours of P_j lies between
  27 and 35 on every word. The mode is 29, and 343 words reach 27. Appending
  546 needs a colour with P_j = 0.
- s ranges over 2–46. The mode is s = 2 (17,752 words), with local peaks at
  s = 8 (15,144 words) and s = 34 (274 words); 2,319 words have s ≥ 25.
- The largest colour class in the catalogue has 155 sites. The class of 545
  has 60–155 sites.
- On every 30th word (4,901 words), 216 are `Rigid` with 545 in place of 546:
  every site of the colour of 545 other than 545 is blocked in each of the
  other five colours. Their endpoint classes have 60–96 sites.

The scripts [`large-branch-catalogue545-terminal-stats.py`](large-branch-catalogue545-terminal-stats.py)
and [`large-branch-catalogue545-rigid.py`](large-branch-catalogue545-rigid.py)
recompute these figures with plain Python from the repository root. They were
written separately from the scripts that first produced them; that check
corrected the split mode and the range of the `Rigid` classes stated here
earlier.

**HEURISTIC.** Saturated endpoint classes of roughly 59–155 sites occur in real
colourings of [1,545]. The complement tools in the [closure matrix](README.md)
also hold at lengths up to 545. An exclusion of terminal classes of 59–155
sites in `Large` must therefore use a property that fails at every length up
to 545. The mod-182 deficiency lower bounds of the sibling project were the one
such candidate identified; the second pass below tests them. The statement
"no proper `Rigid` word through 546 has at least 27 terminal sites" has an
analogue at 545 that the `Rigid` count above refutes, so a proof of it also
needs such a property.

## The dense terminal classes form one instance family

**EMPIRICALLY VERIFIED** (finite identities).

- I546 = [110,218] ∪ [437,546] is sum-free with 219 sites. Its complement in
  [1,546] is Core(109,218) = [1,109] ∪ [219,436], with 327 sites and 20,737
  ordinary Schur triples. The same set without 546, I545, has complement
  Core(109,218) in [1,545].
- R546 = {x ≤ 546 : x ≡ 1, 4 mod 5} is the second recorded 219-site sum-free set
  containing 546. The sibling Lean map `Residual546` sends its complement onto
  Core(109,218) bijectively and preserves triples.
- The [common-core](common-core/README.md) domain [1,109] ∪ [220,438] is exactly
  [1,546] ∖ B₁₁₀ for B₁₁₀ = [110,219] ∪ [439,546]. A proper five-colouring of the
  common core, with B₁₁₀ added as the sixth class, would therefore be a proper
  six-colouring of [1,546].
- Shifting [219,436] up by one maps the triples of Core(109,218) one-to-one onto
  the common-core triples inside [1,109] ∪ [220,437].

**CONJECTURED (short argument from these identities).** A proper five-colouring
of Core(109,218) together with the class I545 is a proper colouring of [1,545],
and conversely. An UNSAT certificate for Core(109,218) would exclude I546,
R546 and the 19 sets Bₐ as terminal classes. All 21 sets contain 182 or 364,
so they lie in the `hhit` case of `large_of_center_cases`. Any model of the
common core restricts to a model of Core(109,218), so the latter is the more
permissive search target.

## Solver measurements on analogues

**EMPIRICALLY VERIFIED.** These are single runs with value-precedence symmetry
breaking on a machine with load 27–28 on 32 cores. The encoders passed the
oracles [1,13] SAT and [1,14] UNSAT with three colours, and [1,44] SAT and
[1,45] UNSAT with four colours.

| Four-colour instance (level 5 analogue) | Sites | Kissat result |
|---|---:|---|
| [1,45] | 45 | UNSAT, 1.16 CPU-s |
| complement of B₄₀ = [40,79] ∪ [159,161] in [1,161] | 118 | UNSAT, 30.3 s |
| Core₄(32,64) = [1,32] ∪ [65,128], the complement of I161 | 96 | UNSAT, 113.0 CPU-s |
| Core₄(28,64) and Core₄(24,64) | 92, 88 | UNKNOWN at 30 s |
| Core₄(p,64) for p = 20, 16, 12 | 84, 80, 76 | SAT, models checked |

The cap residual costs about 97 times the plain [1,45] instance. In a separate
measurement of the four-colour analogue of the decomposition at n = 45, the
`Large` half (at least 9 terminal sites, against a minimum of 8) took 413k
conflicts with CaDiCaL and 436k–439k with Kissat. The plain formula took 385k
and 390k–393k. The ordering clauses of `Normal` stopped both solvers from
finishing within 45–120 CPU-s, against 5–18 CPU-s for the plain formula.

[`large-branch-four-colour-analogues.py`](large-branch-four-colour-analogues.py)
reproduces the table rows with a Kissat binary, from the repository root.

A known-SAT gate, the first catalogue 545-word with its largest class (132
sites) fixed and the remaining 413 sites to be five-coloured, was UNKNOWN after
200 CPU-s with Kissat. No engine tested in this pass has solved a fixed-class
five-colour instance of that size.

**HEURISTIC.** If the level-5 ratio carried over, an UNSAT certificate for
Core(109,218) would cost about 10² times the S(5) proof. Splitting by terminal
size gave CDCL no leverage at the four-colour level.

## Second pass: outcomes of the ranked tests

A second workflow ran the four ranked tests and one more. A separate checker
then re-verified the saved models and reported numbers with its own code.
No proper colouring of [1,546] was found.

**Level-5 ladder, EMPIRICALLY VERIFIED (solver only for UNSAT).** Core₄(21,64)
is SAT, with the model checked. Core₄(p,64) is UNSAT for p = 22, 23, 24, 28 and
32 with Kissat, and with CaDiCaL also for p = 22, 24 and 28. The boundary lies
between 21 and 22. In the same session p = 22 took 7.79M conflicts and p = 32
took 5.79M. So no rung costs less than the full cap residual. The HEURISTIC
estimate of about 10² times the S(5) proof for a certificate covering the dense
classes stands.

**Residual ladder, EMPIRICALLY VERIFIED.** The p = 50 gate passed. The
restriction of the recorded colouring in
[`variable-prefix-gap.md`](variable-prefix-gap.md) is proper on Core₅(50,218),
and Kissat found the rung SAT in 5.7 s. Every rung p = 60, 70, …, 109 was
UNKNOWN at 60 s, which carries no weight either way.

**Mirror control, EMPIRICALLY VERIFIED.** The recorded 538 palindrome was not
produced by a mirror search. It is the first 269 letters of a recorded 538-word
followed by their reverse. The sibling project's stretch engine is the only
engine with a recorded cold re-find of a mirror about 539. Eight runs of 300 s
(144 restarts, 2,396.7 CPU-s) found none. At the engine's recorded rate over
all its settings, about one hit per 1,700–1,850 restarts, a miss had
probability about 0.92, so this result is not evidence about the engine. No
search about 547 was started. None of I546, R546 and the 19 Bₐ is closed under
x ↦ 547 − x. **CONJECTURED.** An exact mirror about 547 therefore cannot have a
dense terminal class, so the residual ladder and a mirror search look at
disjoint sets of words.

**mod-182 deficiency bounds, CONJECTURED and HEURISTIC.** These were the only
complement tool the first pass found that is specific to 546. Every recorded
result of this kind bounds from below the number H of deficient labels in
1…90, or related counts of rainbow labels, splits and class sizes. The
hypotheses of `Large` also bound H only from below. For the labels d in 1…90,
the sets {d, 182−d, d+182} partition [1,272] ∖ {91,182} (EMPIRICALLY
VERIFIED). Each non-deficient label uses two of its own indices, so
H ≥ ⌈(σ−90)/2⌉, where σ counts the splits in [1,272] ∖ {91,182}
(CONJECTURED). Since σ ≥ k − 2 when neither 182 nor 364 is terminal, and
σ ≥ k − 3 otherwise (CONJECTURED), this gives, for example, H ≥ 18 for k ≥ 127
in the first case and H ≥ 9 for k ≥ 110 in the second. In those ranges the
recorded floors carry no extra information. For smaller k no upper bound on H
follows from `Large` or from the recorded results (HEURISTIC; based on the
sources read). The only recorded upper bound,
`RainbowColumns182.rainbow_of_deficient`, gives at most H ≤ 90. The branches
in which every split label is divisible by 7, or every one by 13, are empty for
every word with saturated terminal class (CONJECTURED). Every terminal site
would then be a multiple of 7 or 13, so the site 1 would not be blocked in the
terminal colour.

## Assessment after both passes

**HEURISTIC.** No recorded property of proper words through 546 fails at
every length up to 545. For terminal classes of roughly 59–155 sites, `Large`
is an open problem with no recorded method. The second pass recorded the
follow-ups below; none of them would close `Large`.

1. A search at 546 for maximal sum-free sets of 30–32 sites, using annealing
   restarted from many 33–35-site sets and solver neighbourhoods. Basis: about
   600 CPU-s for about 100 annealing tries. A witness of at most 25 sites would
   bear on `Small`.
2. A rerun of the mirror control with the stretch engine's best recorded
   setting and a stop rule at 10,000 CPU-s. The recorded rate for that setting
   predicts about 2.9 hits, against 0.36 at the rate over all settings.
3. Any longer search campaign, for example an exact mirror about 547, waits for
   a passing control.
