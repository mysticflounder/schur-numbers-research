# From six split pairs to 75 terminal sites

21 December 2026 · Overview · [Counting free sites](../growth.md) · [Trixie receipt](results.out)

**PROVEN on paper, conditional on the finite checks below.** Suppose a
proper ordinary six-colouring through $N=546$ has at most six split
pairs. A sequence of terminal insertions preserves all its terminal
sites and all its split labels and gives **at least 75 terminal sites
including 546**. At least 68 of the new sites can be added together
in $[274,545]$ after saturating the original split support. Every
subset of these high additions works. In particular such a word
implies $K\ge75$, where $K$ is the largest terminal size over all
proper words through 546.

This conditional result uses no Schur or Ramsey bound. It gives no
lower bound of 75 on the terminal size of the original word. The
insertions need not respect any mirror condition or residue structure
of that word.

## The set problem

**PROVEN by direct argument.** Write $A$ for the terminal sites below
$N$ and $k=|A|$. The midpoint doubles to $N$, and each earlier member
forces a distinct split. Hence $k\le6$. If $k=6$ then $A$ contains
182 or 364, since $182+182=364$ forces this split and every split
has an endpoint in $A$.

It therefore suffices to treat *every* sum-free $A\cup\{N\}$ with
$k\le6$ subject just to this additional condition at $k=6$. In
particular we make no assumption that a smaller seed can arise in
a word. Let $F$ be the high sites in $[274,545]\setminus A$ which
can be added singly, and put $D=A\cap[1,271]$. The largest possible
difference between two highs is 271. The site 272 can affect $F$
but can never be a difference between two highs. By the
[free-site count](../growth.md#individual-insertions-and-their-compatibility),

$$
 |F|\ge 272-k(k+3)/2+q+\tau(h-q),\qquad
 \tau(t)=t(t+1)/2,
$$

where $q$ counts high members of $A$ and $h$ counts members in
$[1,136]$. A subset of $F$ can be added simultaneously exactly when
it contains no pair with difference in $D$. This follows by looking
at how two new sites could enter a Schur triple. Their sum and their
doubles exceed $N$.

## Rotating an interval of residues

**PROVEN by direct argument.** Take a fraction $j/m$ and put
$w=\lceil3m/11\rceil$. Say the fraction works for $D$ if each
$d\in D$ satisfies

$$
 w\le jd\bmod m\le m-w.
$$

For a residue $t$, take those $x\in F$ for which $jx\bmod m$
belongs to the $w$ consecutive residues beginning at $t$, cyclically.
Their pair differences cannot belong to $D$, because two residues in
that interval have cyclic distance at most $w-1$. As $t$ ranges
over all $m$ residues, each $x\in F$ is counted exactly $w$ times.
One shift therefore gives at least $\lceil3|F|/11\rceil$ sites.
This averages over the actual admissible sites, including all
deletions caused by $A$. No divisibility condition on $|F|$ or
distribution assumption on the holes is needed.

For $k=0,\ldots,5$ the uniform lower bounds on $|F|$ are
$272,270,267,263,258,252$. The corresponding insertion counts are
$75,74,73,72,71,69$. In each case $k+1$ plus the insertion count
is at least 75. For $k=6$ and $h+q>0$ the lower bound is at least
246, giving 68 insertions. If $k=6$ and $h=q=0$, neither half of
the high band, of length 136, contains any forbidden gap. One half
has at least $\lceil245/2\rceil=123$ members of $F$ even without
a rotation.

## What was checked

**EMPIRICALLY VERIFIED.** Use the 3,429 reduced fractions with
$2\le m\le150$ and $1\le j\le m/2$. Two separate enumerations
produced the same sorted list, byte for byte, with no duplicates.

| Sum-free distances in $[1,271]$ | Extra condition | Sets for which no fraction works |
| --- | --- | ---: |
| 4 | None | 0 |
| 5 | None | 12,332 |
| 6 | Must contain 182 | 511,261 |

**PROVEN by direct argument, conditional on the first row.** A
sum-free distance set of size $r<4$ can be extended to size 4 inside
$[1,271]$. At each step at most $r^2+2r$ values are excluded by
membership, sums with repetition, positive differences and integral
halves. A fraction that works for the enlarged distance set also
works for the original one. This argument concerns distances alone.
We always use the free sites of the actual seed.

**PROVEN by direct argument.** The remaining exceptions can be checked
as actual seeds. At six effective distances the only seed is $A=D$
and it contains 182. At five effective distances take $A=D$, and
also $A=D\cup\{e\}$ for every possible sixth member. The extra site
can be 272 or any high site, with only 364 allowed when $182\notin D$.
Discard a seed only if $A\cup\{546\}$ violates the sum rule.

**EMPIRICALLY VERIFIED.** [The witness checker](witness.cpp) found
at least $74-k$ simultaneous high additions for every such valid
seed. Each resulting full set was tested directly for distinct
entries, range and sum-freeness, including every double.

| Earlier sites $k$ | Candidates | Invalid seeds | Valid seeds checked | High additions checked |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 12,332 | 0 | 12,332 | 69 |
| 6 | 542,361 | 607 | 541,754 | 68 |

For each seed the program marks the occupied highs, sums and
differences using the seed and 546. It repeatedly takes a free high
having the fewest remaining forbidden neighbours and removes its
neighbours. The fixed tie orders are only a means of finding
witnesses. They left ten cases unresolved. [Explicit additions](witnesses.txt)
supply all ten. Each line starts with $k$, then the $k$ earlier
seed sites, then the $74-k$ additions. The checker matches the
seed exactly and consumes every row once. Two five-site cases
reuse a six-site witness by treating 364 as the first addition.

## How to replay the finite coverage

**PROVEN by direct argument.** In [the first enumeration](exceptions.cpp),
a fraction remains live while it works on the chosen distances.
To defeat every live fraction, the completion must contain a distance
that defeats any one chosen live fraction. Partition completions by
the least such additional distance. Remove the smaller alternatives
for this fraction, keeping every smaller distance that does not
defeat it. After choosing $d$, exclude the double and integral half
of $d$, and its sum and absolute difference with each earlier choice.
These are exactly the new sum-free restrictions. When every fraction
has already failed, partition by the least remaining choice. For a
single slot intersect the sets of distances defeating all live
fractions. Together these steps cover every exceptional set once.

[The second enumeration](last.cpp) fixes 182 first in the six-distance
case. It visits all increasing prefixes of the other distances up
to the final slot, using direct checks of the sum equations.
It maintains the fractions that work on the prefix by intersection.
Only the final distance is filtered by the fractions. It must defeat
all survivors. The residue intervals are generated by repeated
addition, independently of the product test in the first verifier.

Run in this directory with GNU C++20 and libstdc++. The [earlier
partial replay](replay.md) is not used by either calculation.

```sh
set -eu
for src in exceptions last witness
do
  g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic -D_GLIBCXX_ASSERTIONS "$src.cpp" -o "$src"
done
export LC_ALL=C
./exceptions > first.txt
./last > second.txt
sort first.txt > first.sorted
sort second.txt > second.sorted
cmp first.sorted second.sorted
uniq -d first.sorted > duplicated
test ! -s duplicated
wc -l first.sorted
sha256sum first.sorted
./witness witnesses.txt < first.sorted
```

Both sorted files on Trixie had 523,593 rows and SHA-256
`8f5236252a43852ccfcc6784f90c9ffe85a5b10a7a22b0cf5b10c6ad2624b570`.
The [receipt](results.out) records the counts. These calculations have
not been certified by Lean.

## Returning to the split support

**PROVEN by direct argument, conditional on the finite checks.** First
saturate the original split support by terminal insertions on existing
splits only. The resulting seed still has $k\le6$ and, at equality,
the required endpoint of the split at 182. All other split pairs
without a terminal site have both endpoints individually blocked.
Each of the $74-k$ new high sites is therefore on a previously matched
pair. Their labels are distinct. By [preservation at fixed support](../growth.md#exact-preservation-at-fixed-support),
moving any subset of them to the terminal colour works, since other
classes only shrink. At a terminal size $t+1$ with $k\le t\le74$,
the resulting number of splits is exactly $t+s-k$, where $s$ was
the original split count. The original pairs lacking the terminal
colour after saturation are unchanged.
