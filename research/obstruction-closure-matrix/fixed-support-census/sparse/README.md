# Terminal sites at fixed split support

21 December 2026

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160.** Suppose a proper
six-colouring of [1,546] has s ≥ 6 splits. Recolouring only endpoints
of existing splits can produce a proper word with the same split
labels and at least **four sites below 546** of colour L = c(546).
Every original L site is retained. At exactly six splits, at most two
pairs in the resulting word lack L. This gives no such bound on the
initial number of terminal sites. Excluding the representatives
remains open.

## Blockers

**PROVEN by direct argument.** Let A consist of the sites of L below
546, with k = |A|. Doubling excludes 273 and no complementary pair
can have L on both ends. Each member of A accounts for one split.
Let D be the other s − k split labels. On a pair of D, move either
endpoint to L whenever the enlarged terminal class stays sum-free.
The old class only shrinks. The pair stays split since the opposite
endpoint has a different colour. Stop when no such move is possible.

At this point both endpoints of every pair in D belong to

    B = (A + A) ∪ {b − a | a,b ∈ A, b > a} ∪ {a/2 | a ∈ A even}.

Indeed, a new sum violation uses the inserted site as sum, one
summand or both summands. A blocker using 546 would need the opposite
endpoint in A or the inserted site to be 273. Hence

    2(s − k) ≤ |B| ≤ k(k+1)/2 + k(k−1)/2 + k = k(k+1).

In particular s ≥ 6 forces k ≥ 3. For a given A let P be **all**
labels x in [1,272] with x and 546−x in B and neither in A. We have
D ⊆ P. Moreover 182 is always split because 182 + 182 = 364, so at
least one of 182 ∈ A, 364 ∈ A or 182 ∈ P holds.

**PROVEN by direct argument, conditional on S(5) ≤ 160.** Each
progression j·[1,161] for j = 1, 2, 3 must meet A. Otherwise
i ↦ c(ji) gives a proper five-colouring through 161, since
161j < 546 and multiplication preserves sums.

## The case k = 3

**EMPIRICALLY VERIFIED.** Two enumerations agree on the full sorted
list of triples and their P, requiring A ∪ {546} sum-free, |P| ≥ 3
and the central split. They also agree on the progression tests.

| Size of P | Before progression tests | After all three tests |
| --- | ---: | ---: |
| 3 | 183 | 49 |
| 4 | 2 | 0 |
| ≥ 5 | 0 | 0 |

[blockers.pl](blockers.pl) generates the 684,640 distinct triples
containing 91, 182, 364 or a pair of distinct elements whose sum or
positive difference is 182. These cover the alternatives for the
central split by inspecting the blocker of 182. [direct.pl](direct.pl)
visits all 26,831,440 triples, first requiring membership or a
possible blocker at 364. For each candidate low endpoint it tests
both insertions by evaluating the ordinary sum equation directly.
[replay.pl](replay.pl) compares both complete lists and checks the
parametric family. See [census.out](census.out).

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160.** Since |P| = 3
in all 49 cases after the progression tests, D = P and s = 6.
Writing f(x) = min(x, 546−x), 45 cases have the form

    A = {a, 182−a, 182+a},   D = {182−2a, 182, f(182+2a)}
    a = 2, 4, …, 90.

The four other cases are listed below.

| A | D |
| --- | --- |
| 78, 182, 208 | 130, 156, 260 |
| 104, 182, 234 | 78, 130, 208 |
| 130, 156, 364 | 26, 234, 260 |
| 156, 182, 260 | 26, 104, 130 |

## Pullback certificates

**PROVEN by direct argument, conditional on S(5) ≤ 160.** Choose u
with ui nonzero modulo 546 for i in [1,161]. At each i take the pair
of residues ±ui modulo 546 with representatives in [1,545]. Use the
following sites as sources for a single colour.

* On a split containing L use the endpoint outside A.
* On a pair in D choose one endpoint, fixed for that pullback.
* Otherwise use both endpoints, which have the same colour. The
  midpoint contributes just one distinct site.

All chosen colours differ from L. Some x + y = z in [1,161] must
therefore be monochromatic. For such a sum all source sites at
x, y and z must have one colour in the original word. Include any
other sites already forced to have their colour by earlier steps.
The resulting set must be sum-free and cannot contain both endpoints
of any pair in D. If no sum passes these tests we have a contradiction.
Otherwise the sites common to every passing set must have one colour,
since at least one passing set is actually monochromatic. Carry that
equality to the next step. This argument permits repeated summands
and permits the multiplier and endpoint choices to change at each step.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160.** [pulls.txt](pulls.txt)
has one line per A. The first three entries give A in increasing order.
Each subsequent group of four gives u and the three actual source sites
chosen on D in increasing order of the labels of D. The last step on
every line leaves no possible sum. There are 45 one-step certificates,
one two-step and three four-step. [check-pulls.pl](check-pulls.pl)
checks coverage against the census, all residues and endpoint choices,
and all 6,480 sums x ≤ y per step, giving [382,320 checks](pulls.out).
The verifier uses no pruning of the triples. The optional
[generator](make_pulls.py) prioritizes short lists of candidate sums
and considers triples with at least two split occurrences. Its pruning
is unnecessary for verification. The computation has no Ramsey input
or assumption excluding smaller split counts.

## Replay

Run in this directory on Trixie. Both checks require only standard Perl
modules. The optional last command regenerates the certificates.

```sh
perl replay.pl | diff -u census.out -
perl check-pulls.pl | diff -u pulls.out -
uv run --offline --no-project python -B make_pulls.py | diff -u pulls.txt -
```

With Perl v5.40.1 the two checks used about 18.2 and 3.1 CPU seconds
respectively. Generation used about 2.5 CPU seconds. These are direct
enumerations with no solver or work limit.

## Consequence for terminal growth

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the preceding
checks.** For a six-split representative just obtained, |D| is 0, 1
or 2. Its terminal class can be enlarged to size 26 by
[terminal growth](../../../../lean/ClassicalSchur/TerminalGrowth546.lean)
and the [two-insertion theorem](../../../../lean/ClassicalSchur/TerminalTwo546.lean).
Indeed, `seven_free` supplies successive insertions up to size 24,
then `two` supplies two compatible insertions. No endpoint of D can
be inserted since its terminal blockers persist. No opposite of an
existing terminal site or midpoint can be inserted. Each addition
therefore creates one split on a formerly matched pair. The enlarged
word has exactly 25 + |D| splits and contains every original split.
This conclusion concerns terminal-only growth. Subsequent ordering of
the other colours could change D.
