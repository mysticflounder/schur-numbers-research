# Simultaneous growth above the midpoint

21 December 2026

**PROVEN on paper, conditional on the [rotation checks](rotations/README.md).**
For six splits the stronger bound is **74 terminal sites below 546**.
The elementary method here also applies at other split counts.

**PROVEN by direct argument, conditional on the small integer table
below.** If a proper word through 546 has six splits, one can retain
all its terminal sites and all six split labels while moving at least
**39 high sites together** to the terminal colour and attaining at
least **45 terminal sites below 546**. First make all possible terminal
insertions within the six split pairs. Then each subset of the high
additions works, with one new split per addition. No Schur or Ramsey
bound is used here. In particular this argument is independent of
the separate exclusion at size 25.

## Individual insertions and their compatibility

**PROVEN by direct argument.** Use $N=546$. A seed $A$ consists of
the sites **below** $N$ of colour $L=c(N)$. More generally all that
is needed for the counting argument is that $A\cup\{N\}$ is sum-free,
allowing doubles, with $A\subseteq[1,545]$. Write $k=|A|$, with
$p$ low members in $[1,272]$ and $q$ high members in $[274,545]$.
The midpoint is excluded by doubling. Write $h$ for the number of
members in $[1,136]$, and $τ(z)=z(z+1)/2$ for any integer $z$.

Let $F$ be the high sites outside $A$ individually insertable into
$A\cup\{N\}$. a high nonmember cannot be blocked by its double. There are at most
$p$ complementary differences using $N$ and $τ(p)-τ(h)$ high sums
of low members. Two high members give neither a high positive
difference nor an in-range sum. For a high member $x$ and a low
member $y$, both $x+y$ and $x-y$ can be high only if
$274+y≤x≤545-y$, requiring $y≤135$. Thus at most $q(p+h)$
occurrences come from these pairs. The count includes repeated
summands. No maximality is needed. Therefore

    |F| ≥ 272 − q − p − τ(p) + τ(h) − q(p+h)
        = 272 − k(k+3)/2 + q + τ(h−q) = B(k,q,h).

Join two distinct members of $F$ when their positive difference
belongs to the low part of $A$. A subset of $F$ can be inserted
simultaneously precisely when it is independent in this graph.
Indeed, a sum of two high sites exceeds $N$. A new violation using
two distinct new sites must have their difference in the seed.
Each site singly was admissible. The graph is triangle-free since
the two successive differences in a triangle would sum to the
third, all three in $A$.

A greedy choice of the smallest remaining vertex deletes that
vertex and at most $p$ larger neighbours. In particular at least
$⌈|F|/(p+1)⌉$ sites can be inserted together. This already gives
at least $⌈(272-k(k+3)/2)/(k+1)⌉$ when the numerator is positive.

## An elementary improvement

**PROVEN by direct argument.** Suppose the independence number
is at most $a$. In any triangle-free graph a vertex has at most
$a$ neighbours and its remaining nonneighbours have independence
number at most $a-1$, since one can adjoin the vertex to their
independent sets. Thus the order is at most
$(a+1)(a+2)/2-1$ by induction from zero.

Use the slightly sharper bound $R(0)=0$. To get $R(j)$ first set
$r=R(j-1)+j+1$, then subtract one from $r$ if $jr$ is odd. In fact
equality at the uncorrected bound requires degree $j$ at **every**
vertex, and the sum of degrees is even. This is an induction using
no external Ramsey estimate.

In the ordered graph on $F$ use the smallest vertex whenever $a>p$.
It has at most $p$ neighbours. The remaining nonneighbours inherit
the same bound on the number of larger neighbours and have independence
number at most $a-1$. After at most $a-p$ such steps apply $R(p)$.
The resulting order bound, also covering $a≤p$, is

    C(a,p) = R(min(a,p)) + max(0,a−p)·(p+1).

The high interval is a union of two intervals of length 136.
Within each interval the number of larger neighbours is at most
$h$, since differences there are at most 135. Apply the same bound
to each induced graph. The following is necessary for independence
number at most $a$.

    B(k,q,h) ≤ min(C(a,k−q), 2C(a,h)).                       (1)

## Numerical bounds for a seed or a word

**EMPIRICALLY VERIFIED by the integer replay below.** Let $a_k$
be the first nonnegative $a$ for which (1) holds at some
$0≤q≤k$, $0≤h≤k-q$. The independence number is at least $a_k$,
since its actual value and the seed counts satisfy (1). Write
$M(k)=k+a_k$. The greedy column uses only the uniform bound
$B_0=272-k(k+3)/2$.

| Seed size k | B₀ | Greedy additions | Simultaneous high additions aₖ | Sites below 546 after growth M(k) |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 245 | 35 | 39 | 45 |
| 7 | 237 | 30 | 34 | 41 |
| 8 | 228 | 26 | 30 | 38 |
| 9 | 218 | 22 | 27 | 36 |
| 10 | 207 | 19 | 25 | 35 |
| 11 | 195 | 17 | 23 | 34 |
| 12 | 182 | 14 | 21 | 33 |
| 13 | 168 | 12 | 19 | 32 |
| 14 | 153 | 11 | 18 | 32 |
| 15 | 137 | 9 | 17 | 32 |
| 16 | 120 | 8 | 15 | 31 |

For $k=0,…,22$ the values of $M(k)$ are

    272,136,92,70,58,50,45,41,38,36,35,34,33,32,32,32,31,31,31,30,29,27,22.

Both $M(k)$ and $a_k$ are nonincreasing on this displayed range.
If only the split count $s$ is known, $k≤s$. Hence the table
also gives valid lower bounds with row index **s** in place of
the seed size for $6≤s≤16$.

## Exact preservation at fixed support

**PROVEN by direct argument.** Let $S$ be the original split labels
and $s=|S|$. While possible, move an endpoint of a split lacking L
to L, keeping the terminal class sum-free. These moves only shrink
the other classes and preserve $S$. Call the resulting seed $A$.
Write $f(x)=\min(x,546-x)$ and $D=S\setminus f(A)$, where $f(A)$
denotes the image. No pair contains two sites of L, so $|D|=s-k$.
Both endpoints of every pair of $D$ are now blocked from entering
L. Their obstructions persist in every sum-free extension of the seed.

For any $Y$ disjoint from $A\cup\{546\}$ in $[1,545]$ with
$A\cup Y\cup\{546\}$ sum-free, all sites of $Y$ therefore lie on
distinct pairs matched in the original word. The midpoint and
complements of $A$ are impossible. For **every** $Z\subseteq Y$,
move exactly $Z$ to L from the fixed-support representative.
The other colours only lose sites, so the result is proper. Its
terminal set below 546 is $A\cup Z$, its split support is the
disjoint union $S\cup f(Z)$, and the pairs lacking L are exactly
$D$ among those splits. For every integer $t$ with
$k≤t≤k+|Y|$ one can take $|Z|=t-k$, giving

    terminal size including 546 = t + 1,
    splits = s + t − k = t + |D|.

An insertion-only continuation starting with this seed cannot
reach $t<k$. If $Y$ is high, each new split has L on its high
endpoint, with the low colour unchanged. The number of high
terminal sites is $q+t-k$. Any selection of the new high sites
can revert simultaneously to their low partners' colours.
These statements persist for all subsets, without assuming
arbitrary reorderings of the other colours. An unrestricted
terminal insertion before fixed-support saturation could consume
a member of $D$ instead of creating a split.

**PROVEN by direct argument, conditional on the integer table.**
For $6≤s≤16$ one may reach $t=25$ using high additions alone
after fixed-support saturation, and continue beyond this stage.
In particular at $s=6$ one reaches 26 sites including 546, of
which at least 19 are high sites below 546. This stage need not be inclusion-maximal.

**PROVEN by direct argument.** The [blocker inequality](sparse/README.md#blockers)
$2(s-k)≤k(k+1)$ gives $k≥3$ at $s=6$. Thus at $t=25$ the
six-split case has at most 28 splits, given that this stage is reached.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the
[sparse](sparse/README.md) and [four-site](sparse-four/README.md)
calculations.** For $s=6,…,9$ we have $k≥4$, and at $s≥10$
we have $k≥5$. At $s=8,9$ the latter conclusion also holds when
the support lies in neither the 7 nor the 13 grid. In particular
from $s=6$ there are exactly $25+|D|$ splits at $t=25$, with
$0≤|D|≤2$. The same at most two exceptional labels persist
in every terminal-only extension of the fixed-support seed.

## Integer replay

Run on Trixie with `uv run --offline --no-project python -B -`
and this standard-input program. No colouring search is involved.

```python
def R(a):
    n = 0
    for j in range(1, a + 1):
        n += j + 1
        n -= (j * n) % 2
    return n

def C(a, p):
    return R(min(a, p)) + max(0, a - p) * (p + 1)

def possible(k, a):
    for q in range(k + 1):
        for h in range(k - q + 1):
            b = 272 - k*(k+3)//2 + q + (h-q)*(h-q+1)//2
            if b <= min(C(a, k-q), 2*C(a, h)):
                return True
    return False

M = []
for k in range(23):
    a = next(i for i in range(273) if possible(k, i))
    M.append(k+a)
    if 6 <= k <= 16:
        b = 272 - k*(k+3)//2
        print(k, b, (b+k)//(k+1), a, M[k])
print(M)
print([next(k for k,m in enumerate(M) if m < K) for K in range(26, 33)])
```
