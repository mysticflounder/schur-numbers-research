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

**CONJECTURED (direct reading of these statements).** Apart from the rigid
25-site case handled by `Small`, `Large` therefore carries the whole upper-bound
question for words through 546. Conversely, S(6) = 545 implies `Large`, since
`Large` concludes `False` from a proper word through 546. `Large` is not on the
current kernel spine of `schurNumber_six`.

## Small maximal sum-free sets containing 546

**EMPIRICALLY VERIFIED.** For each size 38–67, 77–84, 86, 87, 89, 91, 93,
95–113, 116 and 205 there is an inclusion-maximal sum-free subset of [1,546]
containing 546, with doubled summands included. The 64 sets are in
[`large-branch-witnesses546.json`](large-branch-witnesses546.json). Run
[`check-large-branch-witnesses.py`](check-large-branch-witnesses.py) to check
them; a second, separately written brute-force checker also accepted all 64.
The smallest previously recorded size was 51
([`check_large_terminal_witness.py`](check_large_terminal_witness.py)). The
38-site set is

    {25..44} ∪ {89, 111, 135, 159, 181, 182, 249, 272, 296, 320, 386, 388, 410, 433, 434, 500, 524, 546}.

It contains 182 and has nine sites in [274,545]. Every listed set also meets
the three terminal hits implied by `NoFive`: a member at most 161, an even
member at most 322 and a multiple of 3 at most 483.

**CONJECTURED.** No argument that uses only sum-freeness, saturation, size and
those three hits can exclude any of these sizes from `Large`. Among sizes 26–37
no witness is known, and these sizes are the remaining low window for
terminal-only reasoning. Unseeded greedy search reached 41 sites, and a
Kissat run with |A| ≤ 38 returned UNKNOWN after 60 s.

## The known 545-words, read against the terminal structure

**EMPIRICALLY VERIFIED** on the 149,175 distinct words in
[`all-545-words.txt`](../all-545-words.txt) and
[`all-545-words-2.txt`](../all-545-words-2.txt), each rechecked as proper.

- For a colour j let P_j count the pairs {x, 546−x}, x ≤ 272, with both members
  coloured j, plus one if 273 has colour j. Then Σ_j P_j + s = 273, where s is
  the number of splits about 546. The minimum over colours of P_j lies between
  27 and 35 on every word. The mode is 29, and 343 words reach 27. Appending
  546 needs a colour with P_j = 0.
- s ranges over 2–46. The mode is at 6–9, with a second peak at 31–36; 2,319
  words have s ≥ 25.
- The largest colour class in the catalogue has 155 sites. The class of 545
  has 60–155 sites.
- On every 30th word (4,901 words), 216 are `Rigid` with 545 in place of 546:
  every site of the colour of 545 other than 545 is blocked in each of the
  other five colours. Their endpoint classes have 60–99 sites.

**HEURISTIC.** Saturated endpoint classes of roughly 59–155 sites occur in real
colourings of [1,545]. The complement tools in the [closure matrix](README.md)
also hold at lengths up to 545. So excluding the bulk of `Large` needs an
ingredient that fails at every length up to 545. The mod-182 deficiency lower
bounds of the sibling project are the only candidate the triage identified, and
whether they bind in `Large` has not been tested. The `Rigid` statistic shows
that "no proper `Rigid` word through 546 with at least 27 terminal sites" is
not structurally easier than `Large`, because its 545 analogue fails.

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

A known-SAT gate, the first catalogue 545-word with its largest class (132
sites) fixed and the remaining 413 sites to be five-coloured, was UNKNOWN after
200 CPU-s with Kissat. No engine tested in this pass has solved a fixed-class
five-colour instance of that size.

**HEURISTIC.** If the level-5 ratio carried over, an UNSAT certificate for
Core(109,218) would cost about 10² times the S(5) proof. Splitting by terminal
size gave CDCL no leverage at the four-colour level.

## Ranked next tests

The triage ranked these as the cheapest tests that could change the assessment
above. None of them is a route to closing `Large`.

1. A Kissat ladder on Core₅(p,218) = [1,p] ∪ [219,436] for p = 50, 60, …, 109
   at 60 s per rung. The p = 50 rung restricts a recorded partial colouring and
   is known SAT; it is the encoder gate. A model at p = 109 would be a proper
   colouring of [1,546].
2. Constructive search for maximal sum-free sets containing 546 with 26–37
   sites. Each witness removes one size from the terminal-only window.
3. Completion of the level-5 ladder, Core₄(24,64) and Core₄(28,64) at 300 s
   each, to calibrate the cost near the SAT/UNSAT boundary.
4. An exact mirror about 547, behind a control that must first find the
   recorded 538 palindrome (mirror about 539) from a cold start.
