# Extending a five-colouring at 8 and 16

Let D be the [375-site intersection](intersection.md) for Rule 90
complements 6–39 and put E = D ∖ {8,16}. Five-colourability of D is open.

## A restriction that applies to 50 complements

**PROVEN by checked SAT.** In any proper five-colouring of d·[1,136]
for a positive integer d, at most **50 of the 68 even-indexed sites**
2d, 4d, …, 136d can use the two colours at 2d and 4d.
In particular D contains 4·[1,136], so at least 18 multiples of eight
must have one of the other three colours.

The [encoder](pin_bound.py) uses d = 4. Multiplication by a positive
integer preserves and reflects each sum of indices, so any counterexample
at another scale gives one at d = 4 by copying the colours index by index.
The CNF gives each of the 136 sites exactly one colour and forbids every
monochromatic sum, including doubles. Doubling forces 8 and 16 apart,
so name their colours 0 and 1. Name the remaining colours by first use on
the 68 multiples of eight, putting any unused on that row last.

Let t(i,j) mean that at least j of the first i sites on that row use
colours 2–4. Clauses propagate each true threshold forward and increment
it at an outside colour, starting at j = 1. By induction, reaching j
forces t(i,j). Exact counts satisfy the clauses, so the final unit
¬t(68,18) asks whether at most 17 sites can be outside the pair.
The 26,879 clauses were independently reconstructed. CaDiCaL 3.1.0
returned UNSAT, `drat-trim` verified its proof and `cake_lpr` verified
the converted LRAT. This result is external to Lean. A separate run
allowing 18 outside sites returned UNKNOWN at 1,800,000 conflicts.
Sharpness remains open.

**EMPIRICALLY VERIFIED.** Among the 86 UNKNOWN rows in
[results.tsv](results.tsv), 37 complements contain 4·[1,136] and 13
others contain 2·[1,136]. In the latter group the two colours are
those at 4 and 8. The remaining 36 contain no d·[1,136] for positive d.
These counts describe where the restriction applies. No row is excluded
by the bound alone.

**PROVEN in Lean.** On the separate signed row |8i+1|, −68 ≤ i ≤ 34,
the colours at 8 and 16 cover at most **83 of 103** sites. The colour
at 8 cannot repeat one step away, and the colour at 16 cannot repeat
two steps away. In a five-site block using just those colours, a centre
of the first colour forces the neighbours to have the second colour,
a contradiction. A centre of the second forces both ends to have the
first, again forcing the two neighbours to have the second. Each of 20
disjoint blocks therefore needs an outside colour. This
[argument](../../lean/ClassicalSchur/Rule90Pins.lean) uses no small
Schur bound and concerns only this particular pair of colours.

## What blocks a joint extension

**PROVEN in Lean.** Fix a proper colouring of the 373 sites in E.
A colour is blocked at i by 2i of that colour in E, or by two sites of
that colour in E whose sum or difference is i. The summands can coincide.
[Joint.extension](../../lean/ClassicalSchur/Rule90Joint.lean) proves that
a choice at each hole works precisely when both choices are individually
available and they differ. Indeed 8 + 8 = 16 forces the difference, and
it prevents every monochromatic triple using both holes.

Consequently a fixed colouring fails to extend in just three ways,
which can overlap in the first two cases. Site 8 has no choice, site 16
has no choice, or both have the same single choice. To exclude D, it
would suffice to prove that every proper colouring of E fails in one
of these ways. That universal step is open.

**EMPIRICALLY VERIFIED.** Each row below is proper on E. Changes refer
to site numbers. The digits in each file use increasing order of sites.

| Word restricted to E | Available at 8 | Available at 16 |
| --- | --- | --- |
| [First](near-375.txt) | {2} | {2} |
| [Second](near-24140.txt), from nthdegree #24140 | {4} | {4} |
| First with site 4 changed to 2 | ∅ | {2} |
| First with site 137 changed to 2 | {2} | ∅ |
| First with sites 137 and 145 changed to 2 | ∅ | ∅ |
| [Three choices](three8.txt), stored on E | {0,1,4} | ∅ |

**PROVEN in Lean.** For the three-choice word, properness on E, the
exact available colours at 8, and the absence of a choice at 16 are
checked in [MinedFinite](../../lean/ClassicalSchur/MinedFinite.lean).

**PROVEN in Lean.** The two full near-colourings differ in at least 101
positions under all 120 colour permutations, with equality for a suitable
[permutation](../../lean/ClassicalSchur/MinedFinite.lean).

**PROVEN in Lean.** Both have just the two monochromatic sums
8 + 8 = 16 and 8 + 16 = 24. Every proper colouring of D differs in
at least 46 positions from each, even after renaming colours.
The [second certificate](../../lean/ClassicalSchur/Rule90Second.lean)
uses the same [repair argument](intersection.md#distance-from-the-375-digit-word)
as the first, with 513 nodes and 17,140 packed triples.

## If both original colours change

**PROVEN in Lean.** For a fixed labelling, if both 8
and 16 change from their original common colour, the distances increase
to at least **52** from the first word and **58** from the second.
For each target colour the table counts the fewest old sites in that
colour class of E that must be removed to accept the indicated site.

| Word | Site | 0 | 1 | 2 | 3 | 4 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| First | 8 | 20 | 31 | 0 | 37 | 77 |
| First | 16 | 19 | 31 | 0 | 35 | 77 |
| Second | 8 | 37 | 30 | 41 | 29 | 0 |
| Second | 16 | 35 | 27 | 42 | 30 | 0 |

Following the descending insertion scan in nthdegree #24141,
[joint.py](joint.py) exhibits disjoint blockers and checks a deletion
of the same size that makes the insertion legal. Each blocker forces at
least one change. The two target colours differ, so the two families of
blockers are disjoint across colours as well. Minimizing their total over
distinct targets avoiding the original colour gives 50 and 56 changes on E.
Add the two changed holes. The calculation leaves open how to recolour
the displaced sites. The
[Lean proof](../../lean/ClassicalSchur/MinedRule90Distance.lean) checks
all 20 blocker packings and the disjointness argument.

## Seven more necessary conditions on a smaller obstruction

**PROVEN in Lean.** Any subset of D with no proper five-colouring must
meet each of these seven pairs in addition to containing the
[eight required sites](intersection.md#eight-single-site-deletions).

| [Pinned word](pinned.txt) | Pairs that can be deleted while retaining all eight sites |
| --- | --- |
| 1 | (32,48), (32,64) |
| 2 | (32,64), (32,128) |
| 3 | (24,48), (24,96), (48,72), (48,96) |

Each [pair deletion](../../lean/ClassicalSchur/Rule90Pairs.lean)
leaves a proper colouring with 8 assigned 0 and 16 assigned 1.
A subset missing both sites inherits this colouring.

**EMPIRICALLY VERIFIED.** The three words have respectively four,
three and four violations before deletion. The third satisfies every
triple through either pin. Its violations are 24 + 24 = 48,
24 + 48 = 72, 24 + 72 = 96 and 48 + 48 = 96. The search gives no
lower bound on the number of violations for arbitrary words.

## Reproduction

From the repository root, run the following commands with assertions
enabled. The last command generates the proof files locally and requires
`cadical`, `drat-trim` and `cake_lpr`. The repository stores the generator
and CNF digest. Allow about 400 MiB of scratch space for the proofs.

```sh
uv run --no-project python -B research/rule90-546/joint.py
uv run --no-project python -B research/rule90-546/gen_radius.py --second
uv run --no-project python -B research/rule90-546/pin_bound.py scratch/rule90-pins
```

See the [adversarial audit](../../docs/skeptic-joint-2026-12-27.md).
