# The 375 sites shared by Rule 90 complements 6–39

**PROVEN in Lean for the closed-form family.** The intersection D consists of the sites in
[1,544] with residues 0, 4, 5, 6 or 7 modulo 8, plus the 35 sites
1, 9, …, 273. There are 26,656 unordered Schur triples, including doubles.
Five-colourability of D remains open. An exclusion would settle the
[34 cases](README.md#how-many-cases-can-one-subset-exclude) together.

The [Lean entry point](../../lean/ClassicalSchur/Rule90.lean) uses the
residue formula for IDs 6–39. Its theorem `intersection_eq` proves the
intersection identity. The correspondence with the enumerated rows is
checked by [shared.py](shared.py). Rule 90 reachability and the exhaustive
census remain separate from this formalization.

The main declarations are in `ClassicalSchur.Rule90`.

| Result | Lean theorem |
| --- | --- |
| 375 sites and 26,656 sums | [card_D](../../lean/ClassicalSchur/Rule90Near.lean), [unordered_sum_count](../../lean/ClassicalSchur/Rule90Count.lean) |
| Exactly two violations | [near_violations](../../lean/ClassicalSchur/Rule90Near.lean) |
| Eight deletions and necessary sites | [deletion_colourable, requiredSites_of_noFive](../../lean/ClassicalSchur/Rule90Deletions.lean) |
| Distance including colour permutations | [distance_ge, renamed_distance_ge](../../lean/ClassicalSchur/Rule90Distance.lean) |
| Changes on the retained sites | [retained_distance_ge](../../lean/ClassicalSchur/Rule90.lean) |
| Two colours on the signed row | [signedRow_pair_le_95](../../lean-bounds/SchurBounds/Applications.lean) |
| Sharp positive-integer target threshold | [supportMap_threshold](../../lean/ClassicalSchur/Rule90Map.lean) |

## Eight single-site deletions

**PROVEN in Lean.** Each of the following eight choices of x
gives a proper five-colouring of D ∖ {x}.

| Deleted site | Construction |
| --- | --- |
| 8 or 16 | Restrict [near-375.txt](near-375.txt) |
| 137, 145 or 161 | Use the [residue word](residues.txt) of modulus x |
| 278, 294 or 310 | Use the residue word of modulus x/2 |

The 375-digit word, obtained by local search, gives colours 0 through 4
in increasing order of sites in D. Its only monochromatic sums are
8 + 8 = 16 and 8 + 16 = 24. In each modular construction, x is the only
multiple of the modulus in D. The verifier checks all eight restrictions
directly on the integers.

**PROVEN in Lean.** Every non-five-colourable subset of D
must contain all eight sites. Omitting even one would let us restrict
the corresponding colouring to that subset. Whether any such subset
exists remains open.

## Distance from the 375-digit word

**PROVEN in Lean.** Every proper five-colouring of D would differ
from the displayed word in at least **46 sites**, even after renaming
colours. The exclusion covers distances 0 through 45.
Thus filling the hole at 8 or 16 would require changing at least 45 of
the 374 retained colours in that restriction.

**PROVEN in Lean.** Each branch fixes the final colours
on some changed sites and uses the original word elsewhere. For each
current monochromatic sum, record the set of its still-unfixed sites.
Repeated summands contribute one site. A solution below this branch must
change at least one site of each recorded set. A collection of disjoint
sets gives a lower bound on further changes.

When that bound fits the remaining budget, the checker selects one
violation and tries each still-unfixed site with each of its four other
colours. This covers all possible repairs. Only sums containing that site
need updating. A monochromatic sum with all its sites fixed rules out
the branch. Each recursive call fixes one more site, and the checker
raises an error if any branch reaches a proper word within budget.
Permuting a solution's colours still gives a solution, so the bound
holds after any permutation.

The original Python search visits 21,327 nodes. The [certificate
generator](gen_radius.py) chooses branches by looking one move ahead.
The resulting [tree](../../lean/ClassicalSchur/Rule90Tree.lean) has 373
nodes and 11,904 packed triples. The [checker and soundness proof](../../lean/ClassicalSchur/Rule90Radius.lean)
verify each demand, every alternative colour and all disjointness tests.
The Lean kernel evaluates the certificate against the packed word.

## A restriction on the odd sites

**PROVEN in Lean.** On the 103 sites
|8i+1| with −68 ≤ i ≤ 34, any two distinct colours together occupy at most 95 sites
in every proper five-colouring of D. The [compact S(4) proof](../../lean-bounds/SchurBounds/SchurFourCompact.lean)
supplies the `NoFour45` input to [signedRow_pair_le](../../lean/ClassicalSchur/Rule90Signed.lean).

Choose a pair of colours. On 8·[1,45], merge that pair and divide sites
by 8. The four-colour bound forces a monochromatic sum x+y=z in the
merged colouring. The original sum must have used both chosen colours.
Call the repeated colour red and the other blue. These entries are
distances, with the colour of d given by the colour at 8d.

For signed indices separated by d, the two absolute sites either differ
by 8d or add to 8d. Hence they cannot both have the colour of d.
Let b be the blue distance. Around a pivot choose two signed red offsets
separated by b. If z is blue, use −x and y. If y is blue, use x and z.
The roles of x and y may be exchanged.

Suppose the pivot and both neighbours use only red and blue. A red pivot
would force two blue neighbours at the blue distance, so the pivot must
be blue. Place two such pivots b apart. At least one of all sites used
must now be outside the pair. The Python checker runs through 1,958 ordered
choices of the triangle and colour pattern, trying both signs for the
red offsets. In every case it finds at least eight disjoint translates
of such a configuration among the 103 indices. The [Lean proof](../../lean/ClassicalSchur/Rule90SignedPack.lean)
checks the two placements of the blue distance together for each of
the 990 ordered positive pairs with x+y ≤ 45.

## Compressing into an interval

**PROVEN in Lean.** Suppose f maps D into positive integers and for each Schur
triple the image of its support contains the support of some Schur triple.
Then f(544) ≥ 544. The identity attains the bound.

D contains 4·[1,136], so the [dilation argument](README.md#how-far-the-five-colour-bound-reaches)
gives f(4i) = di for d = f(4). For each x in {7,15}, the two doublings
x, 2x, 4x in D give 4f(x)/d in {x,4x,16x}. The triple 7+8=15 must
map to a set supporting a sum. After scaling by 4/d this set has entries
a, 8, b with a in {7,28,112} and b in {15,60,240}. Only {7,8,15}
supports a sum, including doubles. Hence 4 divides d and f(544) = 136d ≥ 544.
This blocks using a map of this kind to pull back a five-colouring of [1,160].

## Replay

Run `uv run --no-project python research/rule90-546/intersection.py`
from the repository root. The verifier needs no solver or private data.
To reproduce the Lean tree, run
`uv run --no-project python research/rule90-546/gen_radius.py`.
The Lean build reads the checked-in tree directly.

## Joint extension at 8 and 16

See [the two-site analysis](joint.md) for the extension criterion, the
second near-colouring, seven additional deletion pairs and bounds on
how often the two colours can occur together.
