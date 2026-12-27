# Rule 90 endpoint sets at 546

**EMPIRICALLY VERIFIED.** The enumeration gives 143 distinct sets of sizes
114 to 273 from 41,388,176 candidate pairs. The interval is I = [1,546].
A set A must contain 546, be sum-free (including equal summands), and be
inclusion-maximal among **all** sum-free subsets of I. The additional
requirement is that its indicator is a Rule 90 window. Start from one finite
nonempty block of ones in infinite zeros, run any nonnegative number of
steps, and read 546 cells from any offset at any power-of-two spacing,
including 1. The first cell represents site 1.

This reproduces the 546 census and tests in the nthdegree research note
*What Rule 90 can contribute to a Schur upper bound*. The scripts and data
here are self-contained. [sets.tsv](sets.tsv) lists every set with one
generating witness. IDs are in order of size, breaking ties by the
integer with bit i set for each i in A.

## Five-colour test

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 for the exclusions.**
[results.tsv](results.tsv) records the test of I ∖ A for each ID.

| Test | Sets |
| --- | ---: |
| Contains [1,161] | 1 |
| Contains 2·[1,161] | 56 |
| Contains 3·[1,161] | 0 |
| No such copy, solver returned UNKNOWN | 86 |

No set is counted under two dilation tests. Restricting a
five-colouring to d·[1,161] and dividing the sites by d would contradict
[the five-colour bound](https://arxiv.org/abs/1711.08076). This uses an
external theorem. The repository's Lean premise about five colours stays open.

For the other 86, CaDiCaL 3.1.0 returned UNKNOWN on each full complement
at a nominal limit of 30,000 conflicts per instance, up from 3,000 in the
note. Kissat 4.0.5 also returned UNKNOWN on all 86 at 100,000 conflicts
per instance. The encoding assigns exactly one of five colours per site, forbids
every monochromatic sum including doubles, and orders colours by first
appearance. Any colouring can be renamed in that order. Before the census
run the script checks the two sides of each Schur boundary for one through
four colours and compares all 127 nonempty subsets of [1,7] against direct
two-colour search. A SAT model is checked directly. Any future UNSAT
answer from this script still needs a proof check.

UNKNOWN supplies no exclusion. A proper five-colouring of any full
complement would give a six-colouring of I by colouring A with the sixth
colour. The experiment found no such witness. The Large case remains open.

## How many cases can one subset exclude?

**EMPIRICALLY VERIFIED.** [shared.py](shared.py) checks the following
restrictions on the 86 unresolved cases. Write Cᵢ = I ∖ Aᵢ. A fixed
non-five-colourable subset H excludes case i by containment when H ⊆ Cᵢ.

* At most **34** of these complements could contain the same H. The
  only possible group of 34 is IDs 6–39. Their intersection has 375 sites.
  CaDiCaL returned UNKNOWN on that intersection at 300,000 conflicts.
  Existence of such an H remains open. [Eight single-site deletions](intersection.md)
  admit five-colourings. Any such H must include all eight sites.
* At least **eight distinct subsets** would be needed to exclude all 86
  by containment. Among IDs 23, 43, 53, 72, 90, 127, 128 and 139, each
  of the 28 pairwise intersections has a checked five-colouring.
* IDs 42–67 share 206 sites. Their intersection admits a five-colouring
  modulo 149. A single H cannot cover those 26 together.

**PROVEN given the finite checks.** For each modulus m in
[residues.txt](residues.txt), the nonmultiples of m in I are five-colourable.
So H must contain a multiple of each m. Choose one each for 129, 137, 139
and 147. For each of the 108 choices, list all unresolved complements that
contain the four sites. Whenever that list has at least 34 entries, all its
entries lie in the 35-element pool consisting of IDs 6–39 and 97.

For every selection of 34 pool members that includes 97, their intersection
lies in C₇ ∩ C₃₈ ∩ C₉₇. The [266-site witness](shared-266.txt) colours that
set in increasing site order. The verifier checks all 34 inclusions and every
sum. This rules out those selections and the full pool. For the eight named
IDs, the verifier finds a modulus with no multiple in each pairwise
intersection. No H can cover two of them. These deductions concern reusing
a fixed subset by containment. They leave open arguments that transform
subsets or use the structure of each case.

For the remaining group of 34, Aᵢ contains exactly the sites in residues
2 and 3 modulo 8 through 8(i+29), then residues 1 and 2 modulo 8 thereafter.
The intersection of their complements is already C₆ ∩ C₃₉. Proving this
375-site set non-five-colourable would handle all 34 at once.

## Why the enumeration is finite

**PROVEN.** Write Pₘ = (1 + x)ᵐ over the field with two elements. One
Rule 90 step multiplies by x⁻¹(1 + x)². A seed on [0,L−1] therefore gives
x⁻ᵗ(1 + xᴸ)P₂ₜ₋₁ after t ≥ 1 steps. For a power of two d, write
2t−1 = md + a with 0 ≤ a < d. Since P₂ₜ₋₁ = Pₐ(x)Pₘ(xᵈ), sampling
at spacing d extracts either zeros or a translate of Pₘ from each of
the two terms. The sampled window is their bitwise XOR.

Put p = 1024 and write m = qp + b with 0 ≤ b < p. In Pₘ = P_b(x)P_q(xᵖ)
every aligned p-cell block is zero or P_b padded with zeros. A 546-cell
window touches at most two blocks. All four choices of adjacent blocks
occur in the doubly zero-padded row P_(p+b) = (1 + xᵖ)P_b. Thus one
can take both windows from this single row, with independent starts.
At time zero the selected sites form an interval or the empty set.
A difference of two suffixes of the window realizes each such interval
using b = p−1, when the row consists of 2p consecutive ones.

Conversely, take starts u and v with opposite last bits. The seed length
2|u−v| is positive. Use t = p+b+1 steps and read at positions
2 max(u,v) − t + 2i for i from 0 through 545. Since
P₂ₜ₋₁ = (1 + x)P_(t−1)(x²), the sampled cells are exactly the XOR
of those two windows. The opposite last bits put 546 in A.
[verify.py](verify.py) evolves the seed by the cellular rule for every
stored witness and checks each possible addition to A.

## How far the five-colour bound reaches

**PROVEN.** Let n ≥ 6 and let f map [1,n] to positive real numbers.
Suppose that for every x+y=z in [1,n], the set {f(x), f(y), f(z)}
contains some Schur triple. The roles may change and a triple may
collapse to a doubling pair. Then f(i) = i f(1) throughout.

Write a,b,c,d,e,h for the first six images. Both {a,b} and {b,d} are
doubling pairs. If a = d then 1+3=4 and 1+4=5 force c and e to be
doubling partners of a. So {b,c,e} lies in {a/2,2a} and contains no
Schur triple, contrary to 2+3=5.

Otherwise normalize by min(a,d). Now {a,d} = {1,4} and b = 2.
Both c and e complete {1,4} to a set containing a triple, so each lies
in {1/2,2,3,5,8}. Testing sums in {2,c,e} leaves just (3,5) and (5,3)
for (c,e). Also h is c/2 or 2c. Of the eight choices for (a,c,e,h)
only (1,3,5,6) gives a triple in {a,e,h}, required by 1+5=6.

Normalize by f(1). At k ≥ 7 suppose all earlier values are fixed and put
t = f(k). If t ≠ k, every unordered split k = i+j must have a doubling
pair i,j, a difference |i−j| = t, or an endpoint in {2t,t/2}.
These account for at most one, one and two splits respectively. At k ≥ 10
there are at least five splits. For k = 7,8,9 omit the doubling pairs
and intersect the positive candidates {k,|i−j|,2i,2j,i/2,j/2} across
the other splits. Each intersection is {k}. The verifier repeats these
finite checks with rational arithmetic.

Consequently a map from [1,161] into I preserving each constraint this
way can use only factors 1, 2 or 3. This exhausts the single-constraint
method for the 86 unresolved complements. Deductions that combine several
constraints are outside this argument.

## Limits of transferring an exclusion

**EMPIRICALLY VERIFIED.** Every A in the census meets K = {149,296,322}.
The set B = {148,161,298,444,447,483,546} is sum-free. Adding any
member of K creates a double. Three of the rows in [residues.txt](residues.txt)
give the five-colourings used here, listed in order from 1 to m−1.
All nine witnesses were obtained by normalizing existing five-colour words
under multiplication by units and permutation of colours. The verifier
checks every same-colour ordered pair modulo m, doubles included.

| x in K | m | Multiples of m in I, all in B ∪ {x} |
| ---: | ---: | --- |
| 149 | 149 | 149, 298, 447 |
| 296 | 148 | 148, 296, 444 |
| 322 | 161 | 161, 322, 483 |

**PROVEN given the checked witnesses and intersections.** For every
sum-free T containing B and every census member A, choose x in A ∩ K.
Reducing modulo the corresponding m five-colours I ∖ (B ∪ {x}) and
hence I ∖ (T ∪ A). Thus **no** non-five-colourable subset of I ∖ A can
be contained in I ∖ T. This rules out transferring an exclusion simply by
reusing the same subset. This argument does not decide five-colourability
of the full I ∖ T.

**EMPIRICALLY VERIFIED.** There are at least 7,784,848,633,463,767,695,985,312,500
distinct maximal T of this kind. The verifier finds 257 sites above 273
outside B individually admissible with B. Join two when their difference
belongs to B. The components are paths of sizes 1 (27 copies), 2, 8, 13,
14, 17, 18 (two copies) and 20 (seven copies).

**PROVEN given the path counts.** An independent set of these sites
extends B without a sum because two high sites sum beyond 546 and the
graph forbids differences in B. A maximal independent set rules out all
other high sites. Extending further to a maximal sum-free set therefore
keeps the exact choice of high sites. Different choices give distinct T.
The number of maximal independent sets in a path satisfies
a₀ = a₁ = 1, a₂ = 2 and aₙ = aₙ₋₂ + aₙ₋₃ for n ≥ 3, splitting on whether
the first vertex or the second is chosen. Multiplication over the paths
gives the stated lower bound.

## Replay

Use Python 3.11 or later and the solver executables on PATH. Run from the
repository root. The direct verifier needs only the Python standard library.
It checks the saved decisions against the dilation test. Rerun the screen
to repeat the bounded searches.

```sh
mkdir -p scratch/rule90-replay
cd research/rule90-546
out=../../scratch/rule90-replay
uv run --no-project python verify.py
uv run --no-project python shared.py
uv run --no-project python intersection.py
uv run --no-project python enumerate_sets.py 546 "$out/sets.tsv"
cmp sets.tsv "$out/sets.tsv"
uv run --no-project python screen.py sets.tsv --solver cadical --conflicts 30000 --output "$out/cadical.tsv"
cmp results.tsv "$out/cadical.tsv"
uv run --no-project python screen.py sets.tsv --solver kissat --conflicts 100000 --output "$out/kissat.tsv"
cmp results.tsv "$out/kissat.tsv"
uv run --no-project python shared.py --solve
```
