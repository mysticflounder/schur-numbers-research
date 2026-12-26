# Parity restrictions at fourteen high sites

**EMPIRICALLY VERIFIED.** The [modulo-four cuts and independent
flow replay](residue-replay.md) reduce the 45 profiles below to
**41**. They remove $(1,8),(2,7),(3,6),(5,3)$, with the low odd
count first. The surviving 50,767 residue tables are necessary
conditions only. Separate terminal-move arguments are outside this
replay bundle.

**EMPIRICALLY VERIFIED.** The [integer checker](check.cpp) replayed
58 exclusions in [prices.txt](prices.txt). Starting from 180 possible
pairs of parity counts, the elementary odd-site count leaves 103.
The additional checks leave 45, as shown below. No realization of
any remaining pair is asserted.

**PROVEN on paper, independently reviewed, conditional on the integer checks.**
Let $A$ be an inclusion-maximal sum-free subset of $[1,546]$ of size
26 containing 546. Suppose exactly 14 members lie in $[274,545]$.
Then the 11 low members include both parities and $A$ has between
8 and 17 odd members. The table gives the more precise restriction.
This treats the upper edge of the [size-26 bound](../upper26/README.md).

### After the parity prices alone

| Odd low count $r$ | Remaining odd high counts $s$ |
|---:|:---|
| 0 | None |
| 1 | 8 |
| 2 | 7–8 |
| 3 | 6–8 |
| 4 | 5–8 |
| 5 | 3–12 |
| 6 | 2–11 |
| 7 | 2–10 |
| 8 | 6–8 |
| 9 | 6–7 |
| 10 | 6 |
| 11 | None |

## Counting odd targets

Write $N=546$, $H=273$, $K=272$, and $S=A\setminus\{N\}$. Use
the actual low labels $L=S\cap[1,K]$ and reflected high labels
$B=\{N-a:a\in S,\ H<a<N\}$. They are disjoint subsets of $[1,K]$,
since a common label gives a sum of two members equal to $N$.
Doubling excludes $H$. Reflection preserves parity.

The sites in $Z=[1,545]\setminus\{H\}$ are covered by occurrences
from members $a\in S$, their complements $N-a$, halves $a/2$ for
even members, unordered sums with repetition below $N$, and positive
differences. Indeed, an uncovered site could be inserted. A new sum
ending at $N$ would require a complement or the midpoint, and all
other possible new triples are accounted for by sums, differences
and halves.

If $o=r+s$ members are odd, mixed-parity pairs provide at most
$2o(25-o)$ odd occurrences. Among these, the $s(14-s)$ high-high
sums lie above $N$. Counting also members, complements and possible
odd halves gives the initial condition

$$
272\le 2o+2o(25-o)+25-o-s(14-s).
$$

## Prices for a single parity

For one parity $k$ choose a function

$$
 f(z)=\min\{az,D,c+b(N-z)\}
$$

with $a\ge1$, $b\ge0$, $0\le c\le D\le N$. Give a site of parity
$k$ the price $f(z)$, and a site of the other parity zero. The price
is nonnegative on $[1,545]$. The total price of occurrences, allowing
also any midpoint hits, must reach the total price of $Z$. Define
the margin to be the occurrence total minus the target total. This
margin and every sum of such margins must be nonnegative.

The checker works with four separately increasing lists, of types
0 through 3 in the order low even, low odd, reflected even, reflected
odd. Their lengths are $11-r,r,14-s,s$. Each label in $[1,K]$ can be
used at most once across all four lists. The destination parity of
any pair is known from the types before choosing the labels. In
particular a difference of two labels from different lists on the
same side has known parity even when their order is unknown.

### Upper bounds for pair prices

Keep the member, complement and possible half prices exact.
High-high sums are omitted. If a pair has the selected parity,
upper-bound the price at its argument $z$ by

$$
 f(t)+\big(f(t+1)-f(t)\big)(z-t)
$$

at any integer anchor $t$. The successive slopes of the minimum
of affine functions are nonincreasing, so summing them from $t$
to $z$ or from $z$ to $t$ proves this inequality on either side.

For low-low sums the argument is $x+y$, including $x=y$.
For a low label $x$ and reflected label $y$, the mixed difference
is $N-y-x$ and the mixed sum is $N-y+x$. In the mixed sum use the
affine bound even beyond $N$. If $x>y$, add the correction

$$
 b(x-y)-c.
$$

Indeed $f(N-y+x)=c-b(x-y)$ there, since $aN\ge D\ge c$.
The corrected value of the exact expression is zero as required
for an absent occurrence, and the corrected upper bound is still
safe. Equality $x=y$ cannot occur. For differences on the same side
use the bound at $z=|x-y|$. Each affine estimate then contributes a
constant and a coefficient times an absolute difference. The sign
of that coefficient is unrestricted.

## Maximizing the resulting bound

For a fixed sequence of prices and anchors, add the upper bounds.
Subtract each price's target total exactly once. Scan labels
$1,\ldots,K$ in increasing order. A state consists of the four counts
of list entries already placed. The initial state has all counts
zero and value zero. Each label may be skipped or placed next in one
list of its parity, up to that list's length. Keep the greatest value
at each state. The following rules account for every nonconstant term.

* Charge each exact single-member price and each linear term at its
  own label. A double contributes twice to the linear coefficient.
* For a term $u|x-y|$, charge $-u$ times the earlier label and
  $+u$ times the later label. The rank of the other endpoint and the
  current counts decide if it has already appeared.
* For the mixed correction, when a reflected label $y$ is placed,
  charge $-by$ for each still-unplaced low label $x$ of the required
  parity relation. At $x$, charge $bx-c$ for each such reflected
  label already placed. This contributes exactly the correction on
  $y<x$ and zero on $x<y$.

Thus every increment is determined by the label, the state and the
chosen list. Induction on the scanned interval gives the maximum
over all disjoint lists, a family including every admissible set.
The implementation uses mixed-radix indices for the counts, with
type 0 varying fastest. Descending destination indices keep each
predecessor in the previous layer. The maximum state count is
$6\cdot7\cdot8\cdot8=2688$. A negative maximum, after adding the
constant, excludes the specified counts.

## Certificate format and replay

Each row contains $r$, $s$, the expected negative maximum and a
string of hexadecimal bytes. A byte is a zero-based index into
the 80 entries of the checker's weight table. In table order the
parameters $(k,D,c,b,a)$ are generated by two loops.

1. For each $k=0,1$, take $D=272,300,340,370$ in turn and
   $c=90,150,210,250,D$ in turn, skipping $D-c>274$. Set $a=1$
   and $b=1$ except that $b=0$ for $c=D$.
2. For each $k=0,1$, take $D=35,65,105,155,205,255,300,355,430,546$.
   At each $D$ take $(c,b,a)=(D,0,1)$ and then $(0,1,546)$.
   After the ten values for that $k$ append $D=300$, $(c,b,a)=(300,0,546)$.

Start with auxiliary label $12+10i+(t\bmod2)$ for the $i$-th low
entry of type $t$ and $120+10i+(t\bmod2)$ on the reflected side.
Ranks start at one. Before each byte, use this initial profile and
the maximizing profiles from prior bytes. Round each mean label to
the nearest integer with halves up. For sum and mixed arguments
evaluate the argument at these rounded labels. For a same-side gap
round the mean of its absolute distances directly. These anchors
only choose valid upper bounds. Recompute the maximizing profile
after each byte, preferring skip and then the smaller type number
on ties. The expected maximum is used only for comparison at the end.

As a cross-check the verifier reconstructs the original members of
each maximizing profile and sums all their occurrences directly.
It checks that this total minus the target total does not exceed
the computed bound. With at most 135 bytes per row, coordinates
at most 272, slopes of magnitude at most 546 and at most 625 pair
occurrences per byte, all totals fit in signed 64-bit integers.
Unreachable states are skipped before addition.

On Trixie, from this directory with a scratch directory in `run`,
use

~~~sh
nice -n 19 g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  -fsanitize=undefined -fno-sanitize-recover=all check.cpp -o "$run/check"
nice -n 19 "$run/check" < prices.txt
~~~

**EMPIRICALLY VERIFIED.** The sanitized run reproduced all 58 negative
maxima and the displayed table in 2.52 user CPU seconds. The final line
was `initial=103 verified=58 left=45`. Passing the restrictions leaves
the corresponding existence questions open.
