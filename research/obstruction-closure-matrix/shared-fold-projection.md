# Folded projections for the Large branch

The [minimum-split projection](minimum-split-projection.md) fixes a terminal
set and identifies equal complementary colours. The arguments below apply
without knowing which, if any, of the locked 545 families contains the prefix.

## A constraint on terminal sites

**PROVEN in Lean, conditional on `NoFive`.** Consider a proper six-colouring
through 546 and take d = 2 or 3. Suppose no multiple of d in [1,273] has
the colour of 546, and every complementary pair of multiples of d whose
sites are both nonterminal has equal colours. Then three terminal multiples
of d in [274,545] sum to 1092, counting repetitions. One of them is at most
161d. In the even progression at least two sites are distinct, since the
only possible all-equal value is 364 and one site is at most 322. In the
multiples-of-3 progression 364 is unavailable. See
[`high_terminal_triple_on_multiples`](../../lean/ClassicalSchur/TerminalFoldProjection546.lean).

The proof works at any scaled length n > 161. Read each pair {i, n − i}
at its lower endpoint. With no low terminal site, this gives a five-colour
word on [1,161]. By `NoFive` it has a monochromatic triple x + y = z.
If an addend is high, reflect that addend and z to obtain a monochromatic
ordinary sum entirely in the low half. With both addends low, z must be
high and terminal. Reflecting z and either addend then shows that
both n − x and n − y must also be terminal. The three sites sum to 2n,
and the original z is at most 161.

At the forced split lower bound, multiples of 3 satisfy the pair-equality
hypothesis. The only possible extra split is at 182 and 364, neither of
which is divisible by 3. In the even progression the pair-equality
hypothesis at that bound applies when one of 182 and 364 is terminal.
All 69 terminal sets in the current witness bank already contain both a
low even site and a low multiple of 3. The new constraint tests profiles
outside the bank with the stated low-site and split restrictions.
The Lean corollary
[`nonterminal_thirds_split_of_late`](../../lean/ClassicalSchur/TerminalFoldProjection546.lean)
forces a nonterminal split on multiples of 3 whenever every terminal
multiple of 3 below 546 is at least 366. Three such sites would sum to at
least 1098.

**PROVEN by construction and checked by enumeration.** For every multiple
m of 3 from 366 through 483 and r in {1,2}, take the terminal set consisting
of the sites congruent to r modulo 3 below m and the multiples of 3 from
m through 546. This gives 80 distinct maximal sum-free sets of size 183.
Two low sites sum to the other nonzero residue class, a low and a high
site sum above the low range in the low site's residue class, and two
high sites sum past 546.

Every omitted multiple of 3 below m is a difference of two included
low sites. An omitted site in residue r above m is the sum of m and
an included low site. An omitted site of the other nonzero residue
below m is the difference between m and an included low site. An omitted
site in that residue above m is a sum of two included low sites, whose
sums in that residue run from 2r through 2(m − 3 + r).

All 80 sets meet each scaled prefix required by the earlier `NoFive`
test and contain one of 182 and 364. Each would need an additional
nonterminal split among multiples of 3. That excludes them at the
lower bound of 182 splits forced by their terminal sites, conditional
on `NoFive`. `Large` still allows more splits.

## Shared constraints on progressions

For each selected terminal set at minimum splits, first retain the sites
of a single progression. In the scaled coordinates label each surviving
complementary class by its lower site, using its surviving endpoint if
it belongs to the centre pair. The two centre sites are forced to split
whenever both survive. Keep only the bans present in every projected
problem under these labels. A proper colouring of any selected profile
would satisfy every shared ban.

**EMPIRICALLY VERIFIED.** The shared constraints on multiples of 3 and
6 admit five-colour assignments. The even sets below ran for up to 60
seconds each with CaDiCaL 3.1.0 and returned UNKNOWN. The reported SAT
assignments were decoded and tested against every shared ban.

| Progression | Terminal-set sizes in the witness bank | Sites | Shared bans after subsumption | Result |
|---|---|---:|---:|---|
| Multiples of 2 | 34 and 37 | 137 | 6,154 | UNKNOWN |
| Multiples of 2 | 34 through 38 | 136 | 5,710 | UNKNOWN |
| Multiples of 3 | 33 through 38 | 91 | 2,394 | SAT |
| Multiples of 3 | 34 and 36 | 91 | 2,627 | SAT |
| Multiples of 6 | 34 and 36 | 45 | 646 | SAT |

For the even progression of sizes 34 and 37, eight distinct subsets must
each use all five colours. For each subset the checker maps [1,45] into
it so that the image of every Schur triple contains a shared ban. Four
colours would therefore give a proper four-colouring of [1,45].
The checker regenerates the ordered four-colour CNF and replays its LRAT
certificate with `cake_lpr`. Adding the 40 resulting palette clauses to
the even problem also returned UNKNOWN within 60 seconds.

## Folded tests for two full quotients

**EMPIRICALLY VERIFIED, with a necessary colouring condition from
`NoFive`.** For the fixed sets of sizes 33 and 116 at minimum splits,
each of 252 folded maps sends [1,161] into the quotient of the terminal
complement.
The maps use cyclic multiples up to sign and both possible centre
representatives when the centre is reached. For each map, the checker
collects the images of Schur triples for which no subset is a quotient
ban. By `NoFive`, at least one tuple in every list must be monochromatic.

The shortest list has 17 tuples for each set. For the size-33 set it has
two binary and fifteen ternary tuples, at multiplier 149. For the
size-116 set it has one binary and sixteen ternary tuples, at multiplier
89. The 252 lists for each profile have abstract hitting number five.
The checker exhausts choices from three disjoint lists to exclude a
four-tuple hit, and verifies a five-tuple hit. It also checks that an
exact one-tuple hit in every list is impossible. A hypothetical colouring
therefore contains at least five distinct monochromatic tuples in the
lists, with at least two in some list. The five-tuple witnesses certify
the hitting number for the lists.

Run the [shared-core checker](check-shared-projection-cores.py) and the
[folded-test checker](check-shared-fold-projection.py) from the repository
root.

```sh
uv run --offline --no-project --no-cache python -B research/obstruction-closure-matrix/check-shared-projection-cores.py --seconds 60
uv run --offline --no-project --no-cache python -B research/obstruction-closure-matrix/check-shared-projection-cores.py --four-colour-control --seconds 35
uv run --offline --no-project --no-cache python -B research/obstruction-closure-matrix/check-shared-fold-projection.py
```
