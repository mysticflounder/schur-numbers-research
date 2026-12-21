# Restrictions on the large terminal branch

20 December 2026. These are intermediate restrictions on `Large` in
[`TerminalTwo546`](../../lean/ClassicalSchur/TerminalTwo546.lean); they do not
exclude the branch or prove S(6) = 545.

## A forced split outside the terminal image

**PROVEN.** In a proper six-colouring through 546, let A be the colour class
of 546. If neither 182 nor 364 belongs to A, the number of mixed pairs
{s, 546−s}, 1 ≤ s ≤ 272, is at least |A|.

For each a in A other than 546, its pair with 546−a is mixed, since a,
546−a and 546 cannot all have the same colour. These pairs are distinct:
two distinct members of A cannot add to 546. In addition, 182 and 364 have
different colours because 182+182=364, so 182 is a mixed label. Its pair
cannot arise from a member of A when both 182 and 364 lie outside A. Hence
the |A|−1 terminal-forced pairs and the pair labelled 182 are distinct.

In particular, the indicated centre subcase of `Large` has at least 26
splits. This is stronger there than the general |A|−1 bound, but it is
still inside the unresolved six-to-272-split row. The argument was reviewed
independently and formalized as `terminal_card_le_splits_of_center` in
[`TerminalCenter546`](../../lean/ClassicalSchur/TerminalCenter546.lean).
The theorem `large_of_center_cases` records the resulting two-case reduction;
both case exclusions remain hypotheses.

## Odd and even terminal sites

**PROVEN in Lean.** Let A be the saturated terminal class of a colouring,
and let r and e count its odd and even members, respectively. Then
136 ≤ r(2e−1). In particular, if |A| ≤ 35, both r and e are at least 3;
if |A| ≤ 26, both are at least 4. The inequality itself does not require
the colouring to be proper.

There are 136 odd sites in {275, 277, …, 545}; let h of them lie in A.
Saturation covers every other such site by a sum or positive difference of
two members of A: it cannot be half a member, since twice the site exceeds
546. Each relevant pair has one odd and one even member. A pair involving
546 gives an in-range high difference only when the odd member is below 273;
there are at most r−h such members. Each of the r(e−1) pairs using another
even member contributes at most one sum and one positive difference. Counting
possible covers, allowing overlaps, gives
136 ≤ h+(r−h)+2r(e−1) = r(2e−1).

For |A| ≤ 26, e ≤ 26−r gives r(2e−1) ≤ r(51−2r). If r≤3, the left side is
at most 135; if e≤3, it is at most 115. The restrictions include the exact-26
case of `Large` and do not exclude it. The argument was independently
reviewed and formalized in
[`TerminalParity546`](../../lean/ClassicalSchur/TerminalParity546.lean).

## A limit of terminal-only reasoning

**PROVEN.** A [high–low coverage count](high-low-obstruction.md) excludes
26-site saturated terminal sets with at least 19 sites in [274,545]. With
exactly 18 such sites, all seven remaining sites below 546 lie in [1,135].
The other `Large` cases remain open.

**PROVEN.** The set A = {274, …, 546} contains 546, is sum-free, is
inclusion-maximal among sum-free subsets of {1, …, 546}, and has 273
members. Any two members have sum greater than 546. For each missing
z ≤ 272, the numbers 274 and 274+z belong to A; for z = 273, 2z = 546.
Thus no missing site can be added while preserving sum-freeness.

Consequently, the terminal class's sum-freeness, saturation and size alone
cannot exclude `Large`; an exclusion must use further constraints, such as
the required colouring of the complement by five sum-free classes.

**PROVEN.** A [19-set family](dense-terminal-family.md) also meets the three
`NoFive`-implied scaled-prefix hits, with terminal sizes 164 through 218 in
steps of three. A five-way complement partition meets the same hit and size
conditions, but is not asserted to be a colouring.

**EMPIRICALLY VERIFIED.** The [21 December survey](large-branch-survey-2026-12-21.md#small-maximal-sum-free-sets-containing-546)
lists maximal sum-free sets containing 546 at every size 38–67 and at many
larger sizes. An earlier smaller saturated sum-free set containing 546 has
51 sites, excludes both 182 and 364, and forces 50 mixed pairs if used as a
terminal class. The explicit set and exhaustive single-insertion check are in
[`check_large_terminal_witness.py`](check_large_terminal_witness.py). This
witness does not supply a colouring of its complement.

**EMPIRICALLY VERIFIED.** A [94-site maximal sum-free example](high545-witness.md)
has 545 as its only site in [274,545]. Thus a terminal-set-only size bound
of 138 cannot hold for every sole high site. No colouring of its complement
is claimed.

## A constraint using the other five colours

**PROVEN, conditional on `NoFive`.** A [path-count argument](high181-cap.md)
limits the high terminal class to 181 sites. A separate checked terminal-set
example shows the bound cannot be improved using saturation and the three
scaled-prefix hit conditions alone; it does not provide a six-colouring.

**PROVEN in Lean, conditional on `NoFive`.**
[Each colour class has at most 219 sites](dense-terminal-cap.md), including
the whole terminal class. A replayed structure proof supplies the Lean bridge's
former structural hypothesis. A Lean theorem gives 218 for colours other than
that of 546; its targeted build and standard-axiom audit passed. The integrated
`ClassicalSchur SchurProofLibrary` build also passed. `NoFive` and `Large`
remain open.

**PROVEN in Lean.** Every proper six-colouring through 546 uses at least five
distinct colours in each scaled prefix {d, 2d, …, 65d} for a positive
integer d with 65d ≤ 546. This follows from the proved four-colour Ramsey bound, without
`NoFive`. In particular, if the terminal colour is absent from such a prefix,
all five other colours occur there. For the one-high-site example the prefix
2, 4, …, 130 avoids the terminal class, so every nonterminal colour must
occur in it. This restricts possible complements; it does not exclude the
terminal example. See
[`TerminalFourPalette546`](../../lean/ClassicalSchur/TerminalFourPalette546.lean).

**PROVEN in Lean, conditional on `NoFive`.** In a proper six-colouring through 546,
for each d ∈ {1, 2, 3}, some multiple jd with 1 ≤ j ≤ 161 has the colour of
546. Otherwise restricting to those multiples and relabelling the other five
colours would give a proper five-colouring of 1 through 161. In particular,
some even terminal site is at most 322. This rules out the terminal-set
example in [the high-site sharpness note](high-site-sharpness.md) as the
terminal class of a proper colouring under `NoFive`: its only even members
are 544 and 546. The `NoFive` input remains open in the public Lean blueprint;
this observation does not prove `Large`. The argument was independently
reviewed and formalized in
[`TerminalMultiples546`](../../lean/ClassicalSchur/TerminalMultiples546.lean).
