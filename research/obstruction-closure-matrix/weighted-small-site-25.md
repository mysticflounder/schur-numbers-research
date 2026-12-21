# A small-site restriction for saturated 25-site terminal sets

**PROVEN, independently audited hand proof.** Let
\(A\subseteq[1,546]\) be sum-free and inclusion-maximal among sum-free
subsets of \([1,546]\), with \(546\in A\) and \(|A|=25\). Then

\[
|A\cap[1,90]|\leq 12.
\]

If equality holds, then \(|A\cap[274,545]|\leq5\).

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
