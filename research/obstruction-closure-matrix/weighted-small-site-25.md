# A small-site restriction for saturated 25-site terminal sets

**PROVEN, independently audited hand proof.** Let
\(A\subseteq[1,546]\) be sum-free and inclusion-maximal among sum-free
subsets of \([1,546]\), with \(546\in A\) and \(|A|=25\). Then

\[
|A\cap[1,90]|\leq 9.
\]

The weighted part of the proof first shows that 12 such sites would force
\(|A\cap[274,545]|\leq5\). The final exclusions combine weighted estimates
with the independently Lean-proved joint-deficit bound.

This is a restriction on a terminal set. It does not assume `NoFive`, does
not assert that its complement is five-colourable, and does not exclude all
25-site terminal sets. The weighted counting argument is adapted from
[`two-insertions.md`](two-insertions.md); it retains a signed cosine term
instead of replacing it by its global upper bound. A companion
[exact-arithmetic checker](check-weighted-small-site-25.py) verifies the
rational comparisons below; the trigonometric inequalities are proved here.

## Weighted covering inequality

Put \(T=\pi/364\), \(w(x)=1-\cos(Tx)\),
\(W=\sum_{x=1}^{546}w(x)\), and \(C=\sum_{a\in A}\cos(Ta)\).
For integer \(b\in[1,546]\), define

\[
f(b)=\mathbf1_{b\leq273\,\text{or}\,b=546}\sin^2(Tb)
     -\cos(Tb/2)+\sin(Tb).
\]

Maximality says that every site outside \(A\) is a sum of two members of
\(A\), a positive difference of two members, or half an even member. Count
the weights of all these possibilities, allowing overlaps. The weights of
members sum to \(25-C\). The identity

\[
w(a+b)+w(|a-b|)=2-2\cos(Ta)\cos(Tb)
\]

shows that unordered sums with repetition and positive differences have
total weight at most \(25^2-C^2+\sum_{a\in A}\sin^2(Ta)\), before
out-of-range sums are removed. Allowing a half for every member contributes
at most \(25-\sum_{a\in A}\cos(Ta/2)\).

Every sum \(546+a\), including \(546+546\), is outside the interval and
contributes \(1-\sin(Ta)\). For each \(273<a<546\), the diagonal sum
\(2a\) is also outside and contributes \(2\sin^2(Ta)\); subtract at least
\(\sin^2(Ta)\). These removed unordered sums are distinct as indexed
pairs. Since all weights are nonnegative, the covering count gives

\[
W\leq 650+\sum_{a\in A} f(a)-C^2-C. \tag{1}
\]

The standard cosine-sum identity gives
\(W=546.5+\tfrac12\cot(\pi/728)\). For \(u=\pi/728\), the bounds
\(\sin u\leq u\), \(\cos u\geq1-u^2/2\), and \(\pi<22/7\) imply

\[
W>\frac{1093}{2}+\frac{1274}{11}-\frac{11}{10192}>662.3. \tag{2}
\]

## Pointwise bounds

For every nonendpoint site \(b\leq545\), write \(u=Tb\) and
\(c=\cos u\). Then

\[
f(b)-2c\leq\frac{55}{24}. \tag{3}
\]

For \(b\leq273\), use \(\sin u\leq1-c^2/2\) and
\(\cos(u/2)\geq\cos(3\pi/8)>3/8\). These give

\[
f(b)-2c<\frac{13}{8}-\frac32c^2-2c\leq\frac{55}{24}.
\]

The half-angle comparison follows from
\(\cos^2(3\pi/8)=(1-\sqrt2/2)/2>(1-71/100)/2>(3/8)^2\).
For \(274\leq b\leq545\), the indicator term in \(f\) vanishes.
If \(u\leq\pi\), put \(y=\cos(u/2)\geq0\); then
\(f(b)=y(2\sin(u/2)-1)\leq y\) and
\(-2\cos u=2-4y^2\), so \(f(b)-2c\leq2+y-4y^2\leq33/16\).
If \(u\geq\pi\), then \(f(b)\leq0\) and \(-2c\leq2\). Both high-site
bounds are below \(55/24\). The sign follows because
\(\cos(u/2)\leq0\) and \(2\sin(u/2)-1>0\) on the relevant interval.

For the small sites \(b\leq90\), we have the sharper estimates

\[
f(b)<\frac7{25},\qquad \cos(Tb)>\frac{71}{100},\qquad
f(b)-2\cos(Tb)<-\frac{57}{50}. \tag{4}
\]

To verify these with rational arithmetic, let \(v=39/50\) and
\(q(u)=u-u^3/6+u^5/120\). The bound \(\pi<22/7\) gives \(u=Tb<v\).
On \([0,v]\), alternating-series bounds give \(\sin u\leq q(u)\),
\(\cos(u/2)\geq1-u^2/8\), and
\(\cos u\geq1-u^2/2+u^4/24-u^6/720\). The polynomial \(q\) is
increasing and the displayed lower polynomial for cosine is decreasing
on this interval. Direct rational arithmetic gives

\[
q(v)=\frac{8791424733}{12500000000}<\frac{704}{1000},\qquad
1-\frac{v^2}{8}=\frac{18479}{20000},
\]
\[
1-\frac{v^2}{2}+\frac{v^4}{24}-\frac{v^6}{720}
=\frac{888637703471}{1250000000000}>\frac{71}{100}.
\]

Consequently \(f(b)<(704/1000)^2+704/1000-18479/20000
=0.275666<7/25\), proving (4).

## Exclusion

Suppose there are at least 13 sites in \([1,90]\), and select any 13 of
them. Completing the square gives
\(-C^2-C\leq-2C+1/4\). Apply (4) to the selected sites, (3) to the
other 11 nonendpoint sites, and \(f(546)=\sqrt2/2<71/100\) with
\(\cos(T546)=0\) to the endpoint. Equation (1) then gives

\[
W\leq650+\frac14+\frac{71}{100}
       -13\cdot\frac{57}{50}+11\cdot\frac{55}{24}
=\frac{396809}{600}<662,
\]

contradicting (2). Thus at most 12 sites of \(A\) lie in \([1,90]\).

## The equality case

Suppose \(A\) has 12 sites in \([1,90]\), and let
\(h=|A\cap[274,545]|\). The site 273 is absent because
\(273+273=546\), so the 12 nonendpoint sites not in the selected small
set comprise \(12-h\) other low sites and \(h\) high sites. For the
small sites, (4) gives \(f(b)-\cos(Tb)<-43/100\).

For another low site, put \(c=\cos(Tb)\). If \(c\geq-1/2\), then
\(\cos(Tb/2)\geq1/2\), so
\(f(b)-c\leq3/2-3c^2/2-c\leq5/3\). If \(c\leq-1/2\), use
\(c>-71/100\) and \(\cos(Tb/2)\geq3c/5+4/5\). The right side is
positive, and squaring confirms the inequality because

\[
\frac{1+c}{2}-\left(\frac{3c}{5}+\frac45\right)^2
=-\frac{(2c+1)(9c+7)}{50}\geq0.
\]

Consequently \(f(b)-c\leq6/5-3c^2/2-8c/5\leq122/75<5/3\).

For a high site with \(u=Tb\leq\pi\), put \(y=\cos(u/2)\geq0\).
The high-site argument above gives \(f(b)\leq y\), hence
\(f(b)-\cos u\leq1+y-2y^2\leq9/8\). For \(u\geq\pi\), use
\(f(b)\leq0\) and \(-\cos u\leq1\). At 546 the contribution is
less than \(71/100\). Since \(-C^2-C\leq-C\), (1) therefore yields

\[
W\leq650+\frac{71}{100}-12\cdot\frac{43}{100}
 +(12-h)\frac53+h\frac98
=665.55-\frac{13}{24}h.
\]

If \(h\geq6\), the right side is at most \(662.3\), contradicting (2).
Hence \(h\leq5\).

## Combining the bounds

Suppose 12 sites lie in \([1,90]\). Write
\(m=|A\cap[1,272]|=24-h\) and
\(\ell=|A\cap[1,135]|\). The equality-case argument gives
\(0\leq h\leq5\), and \(\ell\geq12\). The
[joint-deficit bound](joint-deficit-profiles.md) proves in Lean that the
high-cover surplus

\[
S=m+h(m+\ell)+\frac{m(m+1)}2-\frac{\ell(\ell+1)}2-(272-h)
\]

is an integer slack. The original high-cover inequality proves \(S\geq0\),
so the natural-number subtraction in the Lean theorem agrees with this
integer expression, including when \(h=0\). It satisfies

\[
S\geq\min(\ell,m-\ell)\min(h,\max(\ell,m-\ell)).
\]

Here \(m\leq24\), \(\ell\geq12\), and \(h\leq5\), so the right side
is \(h(m-\ell)\). Put \(D=S-h(m-\ell)\). Increasing \(\ell\) by 1
changes \(D\) by \(2h-\ell-1\leq-3\), so \(D\) is at most its value
at \(\ell=12\). Those values are all negative:

| \(h\) | 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| \(D\) at \(\ell=12\) | −26 | −26 | −25 | −23 | −20 | −16 |

This contradicts the joint-deficit bound. Thus 12 sites in \([1,90]\)
are impossible. The weighted inequality and the table are hand arguments;
the cited joint-deficit theorem is Lean proved.

## Excluding 11 small sites

Suppose instead that \(A\) has at least 11 sites in \([1,90]\). The
joint-deficit bound implies \(h\geq8\): with \(m=24-h\), the maximum of
\(S-\min(\ell,m-\ell)\min(h,\max(\ell,m-\ell))\) over integers
\(11\leq\ell\leq m\) is negative in each of the following cases:

| \(h\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | −14 | −15 | −17 | −17 | −16 | −14 | −11 | −4 |

At \(h=8\), the same difference is \(-2\) when \(\ell=11\), so
\(\ell\geq12\). The finite integer checks are reproduced by the
companion checker.

We use (1) again, now with
\(-C^2-C\leq-C/2+1/16\). Write
\(g(b)=f(b)-\cos(Tb)/2\). The following bounds hold:

* For \(b\leq90\), \(g(b)<-3/40\), by (4).
* For \(b\leq272\), \(g(b)\leq43/30\).
* For \(274\leq b\leq545\), \(g(b)\leq37/54\).
* For \(b\leq135\), \(g(b)<89/80\).
* At 546, \(g(546)<71/100\).

To check the general low-site bound, put \(c=\cos(Tb)>-71/100\) and
use \(\sin(Tb)\leq1-c^2/2\). If \(c\geq0\), then
\(\cos(Tb/2)>7/10\), so \(g(b)<13/10\). If
\(-1/2\leq c\leq0\), then
\(\cos(Tb/2)\geq(82c+141)/200\): the right side is positive and

\[
\frac{1+c}{2}-\left(\frac{82c+141}{200}\right)^2
=-\frac{(2c+1)(3362c-119)}{40000}\geq0.
\]

Hence \(g(b)\leq259/200-3c^2/2-91c/100\leq43/30\). For
\(c\leq-1/2\), the linear half-angle bound established in the equality
case gives \(g(b)\leq6/5-3c^2/2-11c/10\leq11/8<43/30\).

For a high site with \(u=Tb\leq\pi\), put \(y=\cos(u/2)\geq0\).
Since \(\sin(u/2)\leq1-y^2/2\),
\(g(b)\leq1/2+y-y^2-y^3\leq37/54\); its derivative is
\((1-3y)(1+y)\). For \(u\geq\pi\), use \(f(b)\leq0\) and
\(-\cos u/2\leq1/2\). Finally, if \(b\leq135\), then
\(\cos(Tb)>\cos(3\pi/8)>3/8\) and \(\cos(Tb/2)>7/10\); thus
\(g(b)<2-7/10-3/16=89/80\).

If \(h\geq9\), select 11 small sites, and bound the other nonendpoint
sites using at most four more low sites and at least nine high sites. Since
the high-site bound is smaller, (1) gives

\[
W\leq650+\frac1{16}+\frac{71}{100}-11\frac3{40}
       +4\frac{43}{30}+9\frac{37}{54}
=\frac{264739}{400}<662.3.
\]

If \(h=8\), then \(\ell\geq12\) supplies one additional site at most
135 among the five other low sites. In that case

\[
W\leq650+\frac1{16}+\frac{71}{100}-11\frac3{40}
       +\frac{89}{80}+4\frac{43}{30}+8\frac{37}{54}
=\frac{894071}{1350}<662.3.
\]

Both bounds contradict (2). Thus 11 small sites are also impossible.
The joint-deficit theorem is Lean proved;
the trigonometric estimates and the finite arithmetic comparison in this
section are hand arguments with exact-arithmetic checks.

## Excluding 10 small sites

Suppose \(A\) has at least 10 sites in \([1,90]\), and select 10 of
them. At least five selected sites are at most 85, since only five sites
lie in \([86,90]\). The joint-deficit bound forces \(h\geq8\): an exact
check over \(10\leq\ell\leq24-h\) gives these maxima of the surplus
minus the joint-deficit requirement:

| \(h\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | −3 | −4 | −6 | −9 | −13 | −13 | −11 | −4 |

For \(h=8\), the same differences are \(-7\) and \(-2\) at
\(\ell=10\) and 11, respectively; hence \(\ell\geq12\). For \(h=9\),
the difference at \(\ell=10\) is \(-3\), so \(\ell\geq11\).

Use \(g(b)=f(b)-\cos(Tb)/2\) and the weighted bound from the preceding
section. The general low, high and endpoint bounds still apply. For the
selected and intermediate sites, we use the sharper bounds

\[
g(b)<-\frac9{50}\quad(b\leq85),\qquad
g(b)<-\frac{87}{1000}\quad(b\leq90),\qquad
g(b)<\frac34\quad(b\leq135).
\]

To check them, define
\(q(v)=v-v^3/6+v^5/120\),
\(r(v)=1-v^2/2+v^4/24-v^6/720\), and
\(G(v)=q(v)^2+q(v)-1+v^2/8-r(v)/2\). On
\([0,583/500]\), the polynomial \(q\) is nonnegative and increasing,
while \(r\) is decreasing. The alternating-series bounds used above then
give \(g(b)\leq G(v)\) whenever \(Tb\leq v\). Using \(\pi<22/7\),
take \(v=147/200\), \(7771/10000\), and \(583/500\) for the three
site ranges, respectively. Exact rational comparison gives the three
bounds; the checker reproduces the comparisons and angle estimates.

If \(h=8\), the condition \(\ell\geq12\) supplies two more sites at
most 135 among the other six low sites. Thus

\[
W\leq650+\frac{71}{100}+\frac1{16}
 -5\frac9{50}-5\frac{87}{1000}+2\frac34
 +4\frac{43}{30}+8\frac{37}{54}<662.3.
\]

For \(h=9\), at least one other low site is at most 135, yielding

\[
W\leq650+\frac{71}{100}+\frac1{16}
 -5\frac9{50}-5\frac{87}{1000}+\frac34
 +4\frac{43}{30}+9\frac{37}{54}<662.3.
\]

For \(h\geq10\), the general low and high estimates suffice:

\[
W\leq650+\frac{71}{100}+\frac1{16}
 -5\frac9{50}-5\frac{87}{1000}
 +4\frac{43}{30}+10\frac{37}{54}<662.3.
\]

The last bound uses that replacing a low site by a high site reduces the
upper bound. Each case contradicts (2). Hence at most nine sites of \(A\)
lie in \([1,90]\). These estimates and the finite profile checks are hand
arguments with exact arithmetic; the joint-deficit theorem is Lean proved.
