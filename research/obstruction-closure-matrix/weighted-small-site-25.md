# A small-site restriction for saturated 25-site terminal sets

**PROVEN, independently audited hand proof.** Let
\(A\subseteq[1,546]\) be sum-free and inclusion-maximal among sum-free
subsets of \([1,546]\), with \(546\in A\) and \(|A|=25\). Then

\[
|A\cap[1,90]|\leq 13.
\]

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
W>\frac{1093}{2}+\frac{1274}{11}-\frac{11}{10192}>662. \tag{2}
\]

## Pointwise bounds

The following bounds hold:

* If \(b\leq90\), then \(\cos(Tb)>7/10\) and \(f(b)<3/10\).
* If \(b\leq272\), then \(\cos(Tb)>-71/100\) and \(f(b)\leq11/8\).
* If \(274\leq b\leq545\), then \(\cos(Tb)\geq-1\) and \(f(b)<39/100\).
* At 546, \(\cos(Tb)=0\) and \(f(b)=\sqrt2/2<71/100\).

For the first cosine bound, \(90<91\) gives \(Tb<\pi/4\); for the
second, \(272<273\) gives \(Tb<3\pi/4\). Use
\(7/10<\sqrt2/2<71/100\).

For the first bound on \(f\), let \(v=79/100\) and
\(q(u)=u-u^3/6+u^5/120\). Since \(\pi<22/7\), the selected sites have
\(u=Tb<v\). On \([0,v]\), the alternating-series bounds give
\(\sin u\leq q(u)\) and \(\cos(u/2)\geq1-u^2/8\), while
\(q'(u)\geq1-v^2/2>0\). Direct rational arithmetic gives

\[
q(v)=\frac{852469256399}{1200000000000}<\frac{711}{1000},\qquad
1-\frac{v^2}{8}=\frac{73759}{80000}.
\]

Consequently \(f(b)<(711/1000)^2+711/1000-73759/80000
=0.2945335<3/10\).

For \(f(b)\leq11/8\) on \([1,272]\), put \(c=\cos(Tb)\). If \(c\geq0\),
then \(f(b)\leq2-\sqrt2/2<11/8\). If \(-1/2\leq c\leq0\), squaring
shows \(\cos(Tb/2)\geq(2+c)/3\), so
\(f(b)\leq4/3-c/3-c^2\leq49/36<11/8\). If \(c\leq-1/2\), then
\(\sin^2(Tb)\leq3/4\), \(\sin(Tb)\leq1\), and
\(\cos(Tb/2)>\cos(3\pi/8)>3/8\), again giving \(f(b)<11/8\).
For the last comparison, use
\(\cos^2(3\pi/8)=(1-\sqrt2/2)/2>(1-71/100)/2>(3/8)^2\).

For a high site, write \(u=Tb\), so \(3\pi/4<u<3\pi/2\). Its indicator
term vanishes and
\(f(b)=\cos(u/2)(2\sin(u/2)-1)\). When \(u\geq\pi\), the first factor
is nonpositive and the second is positive, since
\(\sin(u/2)\geq\sqrt2/2>1/2\). When \(u\leq\pi\), the first factor is nonnegative and the
second is at most 1, so \(f(b)\leq\cos(3\pi/8)<39/100\). The last
inequality follows from
\(\cos^2(3\pi/8)=(1-\sqrt2/2)/2<3/20<(39/100)^2\).

## Exclusion

Suppose there are at least 14 sites in \([1,90]\), and select any 14 of
them. The site 273 is absent because \(273+273=546\). Let \(h\) count
members of \(A\) in \([274,545]\), and put \(t=10-h\). The ten members
other than the selected 14 and 546 include the \(h\) high sites and \(t\)
other low sites, so \(t\geq0\). The pointwise bounds give

\[
C\geq14(0.7)-0.71t-h=-0.2+0.29t
\quad\text{and}\quad
\sum_{a\in A}f(a)\leq14(0.3)+\frac{11}{8}t+0.39h+0.71
=8.81+0.985t.
\]

Because \(C\geq-0.2+0.29t\geq-0.2>-1/2\), the function
\(-C^2-C\) is decreasing over the relevant range. Substitution in (1)
and completion of the square therefore yield

\[
W\leq658.97+0.811t-0.0841t^2
\leq658.97+\frac{0.811^2}{4(0.0841)}<661,
\]

contradicting (2). Thus at most 13 sites of \(A\) lie in \([1,90]\).
