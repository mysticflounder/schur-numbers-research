# Nine small sites exclude ten high sites

**PROVEN, independently audited hand and exact-arithmetic proof.** Let
\(A\subseteq[1,546]\) be sum-free and inclusion-maximal among sum-free
subsets of \([1,546]\), contain 546, and have \(|A|=25\). If exactly nine
sites lie in \([1,90]\), then the number of sites in \([274,545]\) is not
10. Combined with the [nine-small-site restriction](nine-small-high-25.md),
this leaves 8 or 9 high sites when exactly nine sites lie in \([1,90]\).
The result uses neither `NoFive` nor a colouring hypothesis. It does not
exclude the remaining profiles or close the 25-site case.

## Weighted inequality

Let \(T=\pi/364\), \(C=\sum_{a\in A}\cos(Ta)\), and
\(W=\sum_{n=1}^{546}(1-\cos(Tn))\). Define

\[
f(b)=\mathbf1_{b\leq273\text{ or }b=546}\sin^2(Tb)
       -\cos(Tb/2)+\sin(Tb).
\]

The [weighted maximality proof](weighted-small-site-25.md) gives

\[
W\leq650+\sum_{a\in A}f(a)-C^2-C,\qquad W>662.3.
\tag{1}
\]

Set \(t=39/100\) and \(g(b)=f(b)+t\cos(Tb)\). Completing the square gives

\[
W\leq650+\frac{(1+t)^2}{4}+\sum_{a\in A}g(a).
\tag{2}
\]

If there are exactly nine small sites and ten high sites, 273 is absent
because \(273+273=546\). The 24 nonendpoint sites are therefore nine
in \([1,90]\), five in \([91,272]\), and ten in \([274,545]\).
Since sites in each range are distinct, the sum in (2) is bounded by the
sum of the nine, five and ten largest values of \(g\) in those respective
ranges, plus \(g(546)=\sqrt2/2<71/100\).

The accompanying [exact rational checker](check-nine-small-h10.py) proves
that this upper bound is below \(662.3\), contradicting (1). For orientation,
the rational upper bound is approximately \(662.285950\); this decimal is
not used for the proof. The sites selected by the rational upper-bound
ranking are 82–90, 179–183, and 274–283. They are selected independently
by that bound; the checker does not claim they form a sum-free or maximal set.

## Rational verification

The checker uses Machin's identity
\(\pi=16\arctan(1/5)-4\arctan(1/239)\). The alternating arctangent
series, truncated after 10 and 11 terms, brackets \(\pi\) within a rational
interval of width less than \(10^{-12}\), and verifies that
\(\pi_0=3141592653589793/10^{15}\) lies in that interval. Thus replacing
\(Tb\) by \(u_0=\pi_0 b/364\) incurs argument error less than
\((3/2)10^{-12}\) for the checked sites.

The sine polynomial through degree 29 and cosine polynomial through degree
28 have absolute error less than \(5^{30}/30!<4\cdot10^{-12}\) for
\(|u|\leq5\). For the term \(\cos(u/2)\), the same Taylor error applies
because \(|u/2|\leq5\); its argument perturbation is at most half the
perturbation in \(u\), since cosine is 1-Lipschitz. The function
\(\sin^2 u\) is 1-Lipschitz, and its error from squaring the rational sine
approximation is at most 2.5 times the sine approximation error. Together
with the sine and \(t\cos u\) terms, the total absolute error is strictly
less than \(10^{-9}\) per site. The checker adds that amount before ranking
and summing rational upper bounds for every integer in each range; it uses
exact `Fraction` arithmetic for the comparison with \(6623/10\).

Run from the repository root:

```sh
uv run --no-project python research/obstruction-closure-matrix/check-nine-small-h10.py
```
