# At most fourteen high sites below the endpoint at size 26

**PROVEN by direct argument and independent review, conditional on
the two integer checks below.** Let $A$ be an inclusion-maximal sum-free subset of
$[1,546]$ containing 546, with $|A|=26$. Then $A$ contains at most
14 members of $[274,545]$, and hence at least 11 members of $[1,272]$.
The endpoint itself is excluded from the high count. The argument
uses only the set $A$. It leaves the existence of such sets open.

## The cover and its two halves

Write $N=546$, $H=273$, $K=272$, $S=A\setminus\{N\}$ and $m=25$.
Since doubling is allowed, $H\notin S$. Define

$$
 L=S\cap[1,K],\qquad B=\{N-a:a\in S,\ H<a<N\},
 \qquad p=|L|,\quad q=|B|.
$$

Both sets lie in $[1,K]$, they are disjoint by sum-freeness,
and $p+q=m$. Use increasing indices $\ell_1,\ldots,\ell_p$ and
$b_1,\ldots,b_q$. Let $o$ be the number of odd members of $S$ and
$e=m-o$.

The following occurrences cover $Z=[1,545]\setminus\{H\}$.

* For $a\in S$ take $a,N-a$, and also $a/2$ when $a$ is even.
* For each unordered pair of members of $S$, including a repeated
  member, take its sum if in range. For a pair of distinct members
  also take its positive difference.

Indeed, any site outside the set that could not be inserted must
participate in a forbidden sum. Its roles are the sum, one summand,
or both summands. When the sum is $N$, the site is a complement or
the midpoint. This proves coverage for every integer in $Z$.

Before removing invalid sums, the unordered sums and positive
differences together contribute $m^2$ occurrences. All $\binom{q+1}2$
high-high sums are out of range. Counting all 272 odd sites of $Z$
and all 544 sites gives

$$
 272\le 2o+2oe+e,\qquad
 544\le m^2+3m-o-\binom{q+1}2.
$$

The first bound counts odd members and complements, one sum and
one difference per mixed-parity pair, and at most $e$ odd halves.
Its right side increases up to $o=6$ on $[0,6]$ and there equals
259. Thus $o\ge7$, and the second bound excludes $q\ge17$.

## The parity exception at fifteen high sites

Suppose $q=15$ and $o=7$. Let $u$ count odd members of $B$.
The odd-site bound can be sharpened by omitting the $u(15-u)$
odd high-high sums. Thus $272\le284-u(15-u)$. Since $0\le u\le7$,
we must have $u=0$. In particular $L$ contains seven odd members
and three even ones.

Write $x=|L\cap[1,136]|$. The 272 high sites in $Z$ can be reached
by 25 members or complements on that side, at most
$55-\binom{x+1}2$ low-low sums, and at most $150+15x$ mixed
occurrences. For the last count, each pair $(\ell,b)$ supplies
$N-b+\ell$ and $N-b-\ell$. Both can be high and in range only if
$b>\ell$ and $b+\ell\le272$. This requires $\ell\le135$.
All halves and differences within one side are low. Hence

$$
 97\le55-\binom{x+1}2+15x.
$$

For $x\le3$ the right side is at most 94, so $x\ge4$.

The 136 **even** high sites have at most 18 members or complements,
$\binom82+\binom42=34$ low-low sums and $2\cdot3\cdot15=90$ mixed
occurrences. The total of 142 allows at most six losses. Four
members of $L\cap[1,136]$ already lose at least six even sums,
including doubles. Splitting the four by parity as $k$ and $4-k$
loses $\binom{k+1}2+\binom{5-k}2$, with equality to six only at
$k=2$. A fifth member would also lose its double. Thus exactly
four are small, two of each parity. The remaining even member
$\ell\ge137$ of $L$ loses at least one of the two mixed
occurrences for every $b\in B$. These losses are additional, a
contradiction. We can use $o\ge8$ when $q=15$.

## Truncating the weight at 303

We now treat $q=16$ and $q=15$ with the indicated parity bound.
Give site $z$ weight $\min(z,D)$ for $D=303$. Start with
$m^2+3m-\binom{q+1}2$ slots of weight $D$ each. This includes one
potential half per member of $S$, even when the member is odd.
Write $f(z)=\max(0,D-z)$.

Charge the loss $f(z)$ for each valid occurrence, allowing an
occurrence at the midpoint to contribute its weight as well.
Charge the full $D$ for an absent half or for an out-of-range sum
still counted in the slots. The only such sums come from pairs
with $b<\ell$, since equality is excluded. A mixed sum has loss
$f(N-b+\ell)+D\mathbf{1}_{b<\ell}$, as the first term vanishes
whenever the second applies. A mixed difference has loss $f(N-b-\ell)$.

Let $o_0$ be a lower bound for $o$, and choose $Y\ge0$. Subtract
$Y$ from each odd member's loss, so the adjusted single-member
loss is

$$
 U(a)=f(a)+f(N-a)+
 \begin{cases}
 f(a/2)&a\text{ even},\\
 D-Y&a\text{ odd}.
 \end{cases}
$$

The adjusted total loss must be at most

$$
 C=\left(m^2+3m-\binom{q+1}2-544\right)D
       +\sum_{z\in Z} f(z)-o_0Y.
$$

Indeed coverage requires weight at least $\sum_{z\in Z}\min(z,D)$,
and the adjustment removes $oY\ge o_0Y$. In the sum over $Z$ the
midpoint has been removed, giving $D(D-1)/2-(D-H)$.

## A lower bound by merging two increasing lists

Keep the single-member losses and the inversion charge $D$ for
each $b<\ell$. Linearize the other terms as follows.

* Every within-side difference has loss exactly $D-(x_j-x_i)$
  for $i<j$ in that side's increasing list.
* For each $\ell_i+\ell_j$ with $i\le j$ choose either zero or
  $D-\ell_i-\ell_j$.
* For each $(i,j)$ choose either zero or $D-N+b_j+\ell_i$ for
  the mixed difference and either zero or $D-N+b_j-\ell_i$ for
  the mixed sum. These two choices are independent.

Each choice gives a lower bound at **every** realization. In
particular, choosing a linear expression that turns out to be
negative is safe. Add $h$ such bounds. Write the sum of the
linearized parts as

$$
 c+\sum_{i=1}^p \alpha_i\ell_i+\sum_{j=1}^q\beta_j b_j.
$$

The exact single-member and inversion losses must now be counted
$h$ times. Let $T_x(i,j)$ be the minimum with $i$ low labels and
$j$ reflected labels placed disjointly among $1,\ldots,x$, excluding
the constant $c$. Start with $T_0(0,0)=0$ and all other states
unreachable. The next value is the minimum of the available terms

$$
 \begin{aligned}
 &T_{x-1}(i,j),\\
 &T_{x-1}(i-1,j)+x\alpha_i+h\big(U(x)+jD\big),\\
 &T_{x-1}(i,j-1)+x\beta_j+hU(N-x).
 \end{aligned}
$$

These are exactly the choices to skip $x$, use it in $L$, or use
it in $B$. Each newly placed low label exceeds all $j$ reflected
labels already present, accounting once for each inversion.
Omit negative indices and unreachable states. The program permits
all disjoint lists of the given sizes, so the minimum includes every
admissible realization even though it does not check sum-freeness
or parity counts. A necessary condition is
$c+T_K(p,q)\le hC$.

## Reproducing the integer checks

**EMPIRICALLY VERIFIED.** The [integer checker](tail.cpp) returned
the following results on Trixie with undefined-behavior sanitization.
Positive differences violate the necessary condition.

| $q$ | $o_0$ | $Y$ | $h$ | $c+T_K(p,q)$ | $hC$ | Difference |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 0 | 0 | 2 | 107723 | 103566 | 4157 |
| 15 | 8 | 80 | 255 | 14277931 | 14277705 | 226 |

An independent Trixie build with undefined-behavior sanitization and
standard-library assertions returned the same two margins. The audit
checked both signs of the mixed terms, the strict inversion, the
removed midpoint, the $o=7$ parity argument and the exact treatment
of all doubled summands. The positive margins use integer comparisons.
This private source note predates the public kernel-checked tables used by
`Upper26Conclusion.high_at_most_fourteen`. The two minima here are the
independent integer replay; the theorem's Lean certificates are separate.

The choices of linear expressions are reproducible. Start with
auxiliary coordinates $\ell_i=11i$, $b_j=98+11j$, using indices
from 1. In round $h$ average this initial profile and the $h-1$
previous minimizing profiles coordinate by coordinate, rounding to
nearest integer with halves rounded up. Choose a linear expression
precisely when it is positive at the average. Add these expressions
to the accumulated bound, minimize it and recover a minimizing list
by reversing the recurrence. Ties prefer skip, then low, then
reflected. The initial and averaged profiles only select valid
inequalities. They need not obey the site constraints.

The largest state indices are $x=272$, $i=10$, $j=16$. There are
at most 625 pair terms per round and each linear coefficient receives
at most two unit changes per term. Across 255 rounds its magnitude
is at most 318750. Profile sums are at most $274\cdot255$. The
constant, the cost of any partial path with at most 25 placements,
and the final comparison fit within $2^{34}$ in magnitude using
64-bit arithmetic. The sentinel $2^{50}$ is never added to a cost.

Run from this directory on Trixie, using a scratch output path.

~~~sh
nice -n 19 g++ -std=c++17 -Wall -Wextra -Wpedantic -O2 \
  -fsanitize=undefined -fno-sanitize-recover=all tail.cpp -o "$run/tail"
nice -n 19 "$run/tail"
~~~
