# High sites when a 25-site terminal set has nine small sites

**PROVEN, independently audited hand proof.** Let
\(A\subseteq[1,546]\) be sum-free and inclusion-maximal among sum-free
subsets of \([1,546]\), with \(546\in A\), \(|A|=25\), and
\(|A\cap[1,90]|=9\). If \(h=|A\cap[274,545]|\), then

\[
8\leq h\leq10.
\]

The result assumes neither `NoFive` nor a five-colouring of the complement.
It does not assert that a set with these properties exists and does not
exclude all 25-site terminal sets. The proof uses the Lean-proved
[joint-deficit bound](joint-deficit-profiles.md), a high-sum collision
count, and a weighted estimate. The finite profile and rational checks are
reproduced by [check-nine-small-high-25.py](check-nine-small-high-25.py).

## The joint-deficit profiles

Put \(C=A\cap[1,272]\), \(L=C\cap[1,135]\), and
\(H=A\cap[274,545]\). Let \(m=|C|\), \(\ell=|L|\), and
\(h=|H|\). Because \(273+273=546\), the site 273 is absent and
\(m=24-h\); also \(\ell\geq9\).

The Lean-proved joint-deficit bound says that

\[
S=m+h(m+\ell)+\frac{m(m+1)}2-\frac{\ell(\ell+1)}2-(272-h)
\geq\min(\ell,m-\ell)\min(h,\max(\ell,m-\ell)).
\]

The original high-cover inequality establishes that the integer slack
\(S\) is nonnegative, so this expression agrees with the natural-number
subtraction used in the Lean theorem. For each \(h=0,\ldots,7\), maximize
the left side minus the right side over integers \(9\leq\ell\leq m\):

| \(h\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 7 | 6 | 4 | 1 | −3 | −8 | −11 | −4 |

In the first four columns, the only nonnegative case is \(\ell=9\).
Thus any case with \(h\leq7\) has \(h\leq3\) and \(\ell=9\).

## Ruling out at most three high sites

In this section \(\ell=9\), so all sites of \(L\) lie in \([1,90]\).
Let \(R=C\setminus L\) and \(r=|R|=15-h\). Every high sum of one site
of \(L\) and one of \(R\) lies in \([274,362]\), which has 89 sites.
Sums of two sites of \(L\) are below the high interval, while \(R+R\)
contributes at most \(r(r+1)/2\) values. Maximality covers every high
nonmember by a sum or difference of terminal members: it cannot be half a
terminal member. The differences with 546 contribute at most \(m\), and
the high/low pairs contribute at most \(h(m+9)\). Therefore, for
\(h=0,1,2\), these are the respective total upper capacities:

| \(h\) | 0 | 1 | 2 |
|---:|---:|---:|---:|
| \(m+h(m+9)+89+r(r+1)/2\) | 233 | 249 | 264 |
| High nonmembers \(272-h\) | 272 | 271 | 270 |

Each capacity is too small.

For \(h=3\), we have \(m=21\), \(r=12\), and 269 high nonmembers.
Endpoint differences, unpenalized high/low pairs, and \(R+R\) give at
most \(21+90+78=189\) covers. Thus at least 80 distinct high \(L+R\)
sums, and hence at least 80 pairs \((s,d)\in L\times R\) with
\(s+d\geq274\), are required.

Fix a high terminal site \(b\). Call \(s\in L\) deficient if \(b-s\)
and \(b+s\) are not both high; call \(d\in R\) deficient if neither
\(b-d\) nor \(b+d\) is high. Each high-sum pair has a deficient endpoint:
the region in which both \(b\pm s\) are high,
\([274+s,545-s]\), is disjoint from the region in which either \(b\pm d\)
is high, \([274,545-d]\cup[274+d,545]\), when \(s+d\geq274\).
One endpoint meets at most 12 such pairs, so each of the three high sites
has at least \(\lceil80/12\rceil=7\) deficient endpoints. The total
capacity is consequently at most \(189+89-3\cdot7=257<269\), a
contradiction. Hence \(h\geq8\).

## A weighted upper bound on high sites

Set \(T=\pi/364\), \(w(x)=1-\cos(Tx)\),
\(W=\sum_{x=1}^{546}w(x)\), and \(C_0=\sum_{a\in A}\cos(Ta)\). Define

\[
f(b)=\mathbf1_{b\leq273\,\text{or}\,b=546}\sin^2(Tb)
      -\cos(Tb/2)+\sin(Tb).
\]

The weighted maximality count, detailed in
[`weighted-small-site-25.md`](weighted-small-site-25.md), gives

\[
W\leq650+\sum_{a\in A}f(a)-C_0^2-C_0,\qquad W>662.3.
\tag{1}
\]

For completeness, the count covers missing sites by sums, differences and
halves. The identity
\(w(a+b)+w(|a-b|)=2-2\cos(Ta)\cos(Tb)\) bounds the unordered sums and
differences; removing the out-of-range sums \(546+a\) and a nonnegative
part of each out-of-range high diagonal gives the displayed \(f\)-terms.
The lower bound follows from
\(W=546.5+\frac12\cot(\pi/728)\), \(\pi<22/7\),
\(\sin u\leq u\), and \(\cos u\geq1-u^2/2\).

Put \(g(b)=f(b)+3\cos(Tb)/4\). Completing the square in (1) gives

\[
W\leq650+\frac{49}{64}+\sum_{a\in A}g(a). \tag{2}
\]

The pointwise bounds needed below are

\[
g(b)<\frac{81}{100}\ (b\leq90),\qquad
g(b)\leq\frac{1177}{864}\ (b\leq272),\qquad
g(b)<-\frac15\ (274\leq b\leq545),
\]

and \(g(546)=\sqrt2/2<71/100\). Their proofs follow.

For a small site let \(u=Tb\), \(c=\cos u\), and \(v=39/50\).
The bounds \(\pi<22/7\) and \(b\leq90\) give \(u<v\). Taylor
inequalities and exact rational arithmetic give

\[
\sin u<\frac{704}{1000},\qquad
\cos(u/2)\geq\frac{18479}{20000},\qquad
c>\frac{71}{100}.
\]

For instance, use \(u-u^3/6+u^5/120\) for sine,
\(1-u^2/8\) for the half-angle cosine, and
\(1-u^2/2+u^4/24-u^6/720\) for the full-angle cosine. Since
\(1-c^2+3c/4\) decreases for \(c\geq71/100\), this gives

\[
g(b)<1-(71/100)^2+\tfrac34(71/100)
       +\tfrac{704}{1000}-\tfrac{18479}{20000}
=\frac{16169}{20000}<\frac{81}{100}.
\]

For any low site, put \(c=\cos(Tb)\). If \(c\geq-1/2\), squaring
shows \(\cos(Tb/2)\geq(2+c)/3\); also
\(\sin(Tb)\leq1-c^2/2\). Hence
\(g(b)\leq4/3-3c^2/2+5c/12\leq1177/864\). If \(c\leq-1/2\),
then \(\sin^2(Tb)\leq3/4\), \(\sin(Tb)\leq1\), and
\(\cos(Tb/2)>\cos(3\pi/8)>3/8\). Thus \(f(b)<11/8\) and
\(g(b)<1\).

For a high site write \(u=Tb\). If \(u\leq\pi\), put
\(y=\cos(u/2)\). Since \(0\leq y\leq\cos(3\pi/8)<383/1000\) and
\(\sin(u/2)\leq1-y^2/2\),

\[
g(b)\leq-\frac34+y+\frac32y^2-y^3
       \leq-\frac{203148387}{1000000000}<-\frac15.
\]

The polynomial is increasing on \([0,383/1000]\); the half-angle bound
follows by squaring and using \(\sqrt2/2>707/1000\). If
\(\pi\leq u\leq4\pi/3\), then \(f(b)\leq0\) and
\(\cos u\leq-1/2\). If \(4\pi/3\leq u<3\pi/2\), then
\(\cos(u/2)\leq-1/2\), \(\sin(u/2)\geq\sqrt2/2>7/10\), and
\(f(b)=\cos(u/2)(2\sin(u/2)-1)<-1/5\); also \(\cos u\leq0\).
Both cases give the stated high bound.

Besides the nine small sites and 546, there are \(15-h\) other low sites
and \(h\) high sites. If \(h\geq11\), the pointwise bounds and (2) give

\[
W<650+\frac{49}{64}+\frac{71}{100}+9\frac{81}{100}
 +4\frac{1177}{864}-\frac{11}{5}
=\frac{5719807}{8640}<662.3.
\]

Replacing further low sites by high sites only reduces this upper bound.
The result contradicts (1), so \(h\leq10\). Together with the lower
bound, this proves \(8\leq h\leq10\).
