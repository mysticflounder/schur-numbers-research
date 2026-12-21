# Nine small sites exclude the h=8, ℓ=12 profile

## Preamble

**PROVEN, independently audited hand and exact-arithmetic proof.** No
inclusion-maximal sum-free set \(A\subseteq[1,546]\) containing 546 has
\(|A|=25\), \(|A\cap[1,90]|=9\), \(|A\cap[274,545]|=8\), and
\(|A\cap[1,135]|=12\).

The result uses neither `NoFive` nor a colouring hypothesis. It excludes
one profile and does not close the size-25 case or `Large`. The enclosure
used below is a hand-proved consequence of maximality; the weighted
certificate is an exact rational computation, not a Lean theorem.

## Structural enclosure

Suppose such a set exists. Since \(273+273=546\), the site 273 is absent.
Put \(L=A\cap[1,135]\), \(R=A\cap[136,272]\), and
\(H=A\cap[274,545]\). Their sizes are 12, 4, and 8. The independently
audited [near-critical profile argument](nearcritical-h8-25.md) proves that,
with \(d=\min R\),

\[
H\subseteq[546-d,273+d]. \tag{1}
\]

For reference, that argument uses the high-blocker slack 34 and the graph
of pairs \((c,r)\in L\times R\) with \(c+r\geq274\). Its 48−e nonedges
consume low-pair slack. Each high site has at least \(\lceil e/12\rceil\)
deficient endpoints because deficient endpoints cover all \(e\) edges.
Thus \(48-e+8\lceil e/12\rceil\leq34\), forcing \(e\geq46\). Each
vertex in \(R\) has at least ten neighbours. If one were nondeficient at a
high site, at least ten of its neighbours would be deficient there, while
each of the other seven high sites has at least four deficiencies; their
total 38 exceeds the slack 34. Hence every \(r\in R\) is deficient at
every high site, giving (1).

Because \(R\) has four distinct integers at most 272, \(d\leq269\).
The interval in (1) has \(2d-272\) integer sites and contains eight
distinct members of \(H\), so \(d\geq140\). Thus there are exactly 130
possible integer values \(140\leq d\leq269\).

## Weighted exclusion

Let \(T=\pi/364\), \(C=\sum_{a\in A}\cos(Ta)\),
\(W=\sum_{n=1}^{546}(1-\cos(Tn))\), and

\[
f(b)=\mathbf1_{b\leq273\text{ or }b=546}\sin^2(Tb)
       -\cos(Tb/2)+\sin(Tb).
\]

The [weighted maximality proof](weighted-small-site-25.md) gives

\[
W\leq650+\sum_{a\in A}f(a)-C^2-C,\qquad W>662.3. \tag{2}
\]

Set \(\lambda=9/10\) and \(g(b)=f(b)+\lambda\cos(Tb)\). Completing
the square in (2) gives

\[
W\leq650+\frac{(1+\lambda)^2}{4}+\sum_{a\in A}g(a). \tag{3}
\]

There are exactly nine sites in \([1,90]\), three in \([91,135]\),
four in \([d,272]\), and eight in the enclosure (1), plus 546. The
sites are distinct within each range. For each possible \(d\), bound
their contributions by the respective top 9, 3, 4, and 8 values of \(g\)
on these ranges. The low interval \([d,272]\) is allowed to select four
sites without requiring one to equal \(d\), which only increases this
upper bound. Finally \(g(546)=\sqrt2/2<71/100\).

The [exact checker](check-nine-small-h8-l12.py) proves that all 130 upper
bounds obtained from (3) are below \(6623/10\), contradicting (2). The
largest computed rational bound is approximately 661.317019406, at
\(d=227\); this decimal is for orientation and is not used in the proof.

## Exact arithmetic

The checker brackets \(\pi\) by Machin's identity
\(\pi=16\arctan(1/5)-4\arctan(1/239)\) and alternating arctangent
series truncated after 10 and 11 terms. It verifies that
\(\pi_0=3141592653589793/10^{15}\) lies in the bracket, whose width is
less than \(10^{-12}\). For checked sites \(b\leq545\), replacing
\(Tb\) by \(u_0=\pi_0b/364\) changes the angle by less than
\((3/2)10^{-12}\).

The sine polynomial through degree 29 and cosine polynomial through degree
28 have error below \(\delta=4\cdot10^{-12}\) for \(|u|\leq5\), since
\(5^{30}/30!<\delta\). The same error bound applies to the half-angle
cosine. Squaring the sine approximation contributes at most \(5\delta/2\);
the remaining sine, half-angle cosine, and \(\lambda\) times cosine terms
contribute at most \((2+\lambda)\delta\). Since \(\sin^2\), sine, and
cosine are 1-Lipschitz, the angle substitution contributes at most
\((1+1/2+1+\lambda)(3/2)10^{-12}\). The sum is less than \(10^{-9}\).
The checker adds \(10^{-9}\) to each rational site approximation before
ranking and uses exact fractions for every comparison.

From the repository root, run:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/check-nine-small-h8-l12.py
```
