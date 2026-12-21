# An interval-cover restriction for saturated terminal sets

Let
\(A\subseteq[1,546]\) be sum-free and inclusion-maximal among sum-free
subsets of \([1,546]\), with \(546\in A\). Write

\[
\begin{aligned}
k&=|A|,& C&=A\cap[1,272],& H&=A\cap[274,545],\\
m&=|C|,& h&=|H|,& w&=\max H-\min H.
\end{aligned}
\]

Assume \(H\ne\varnothing\). Suppose \(C\) is covered by two nonempty
integer intervals \(I_1=[u_1,v_1]\subseteq[1,135]\) and
\(I_2=[u_2,v_2]\subseteq[136,272]\), of respective lengths
\(a=v_1-u_1+1\) and \(b=v_2-u_2+1\). Either intersection \(C\cap I_i\)
may be empty. Then

\[
275\leq k+4w+3a+5b. \tag{1}
\]

**PROVEN in Lean.**
[`ClassicalSchur.TerminalIntervalCollision546.IntervalMaximal.maximal_cover`](../../lean/ClassicalSchur/TerminalIntervalCollision546.lean)
proves (1) for the same maximal-set and low-interval hypotheses, using the
width of any supplied high enclosure [x,y]⊆[274,545]. Choosing x=min H and
y=max H gives the stated form. The theorem was independently audited and
passed targeted Lean checking, the full integrated build, and the comparator
axiom audit with standard axioms.

If either \(\max H\leq273+u_1\) or \(\min H\geq546-u_1\), then

\[
275\leq k+2w+2a+4b. \tag{2}
\]

**PROVEN in Lean.** `IntervalMaximal.maximal_cover_strip` in the same module
proves the edge-strip strengthening for any supplied high enclosure [x,y]
whose endpoints satisfy y≤273+u₁ or x+u₁≥546. It passed independent audit,
targeted checking, the full integrated build, and the comparator axiom audit
with standard axioms. Taking the endpoints of H gives (2).

These are terminal-set restrictions. They do not assume `NoFive`, do not
assert that the complement is five-colourable, and do not exclude all
25-site terminal sets. Although the result takes \(H\ne\varnothing\) as
an explicit premise, the existing maximality theorem
[`TerminalHigh546.high_of_maximal`](../../lean/ClassicalSchur/TerminalHigh546.lean)
establishes the presence of a high site under these terminal-set hypotheses.

## Covering the high interval

The site 273 is not in \(A\), since \(273+273=546\). Consequently
\(k=1+m+h\). The high interval \([274,545]\) contains \(272-h\) sites
outside \(A\). By maximality, each is a sum of two members of \(A\), a
positive difference of two members, or half an even member. Half an even
member cannot lie in this high interval. Thus the high nonmembers are
covered by

* \(546-C\), containing at most \(m\) sites;
* the high sites among \(H+C\) and \(H-C\); and
* the high sites among \(C+C\).

No high sum uses 546 or two members of \(H\). A difference between two
members of \(C\) or two members of \(H\) is at most 271, and a difference
between 546 and a member of \(H\) is at most 272. These cases need no
additional high blockers.

## Counting interval covers

Let \(x=\min H\) and \(y=\max H\), so \(y-x=w\). For \(i=1,2\),
the sums \(H+I_i\) are contained in \([x+u_i,y+v_i]\), and the
differences \(H-I_i\) are contained in \([x-v_i,y-u_i]\). Each of these
integer intervals has length \(w+a\) when \(i=1\), and \(w+b\) when
\(i=2\). Intersecting with the high target can only reduce the counts;
the difference interval may have a negative lower endpoint.

Sums of two elements of \(I_1\) are at most 270 and do not reach the high
target. The interval \(I_1+I_2\) has length \(a+b-1\), and \(I_2+I_2\)
has length \(2b-1\). Counting every possible cover, including overlaps,
therefore gives

\[
\begin{aligned}
272-h
&\leq m+2(w+a)+2(w+b)+(a+b-1)+(2b-1)\\
&=m+4w+3a+5b-2.
\end{aligned}
\]

Substituting \(k=1+m+h\) proves (1).

If \(\max H\leq273+u_1\), then \(b-c\leq273\) for every \(b\in H\)
and \(c\in C\), so \(H-C\) contributes no high blocker. If
\(\min H\geq546-u_1\), then \(b+c\geq546\) for every such pair, so
\(H+C\) contributes none. Omitting either entire sign from the count
gives

\[
272-h\leq m+(w+a)+(w+b)+(a+b-1)+(2b-1),
\]

which simplifies to (2).

## Examples and scope

For \(k=25\), (1) requires \(4w+3a+5b\geq250\). In particular, no
such maximal set has \(w\leq10\) and both covering intervals of length
at most 20: those assumptions give a right-hand side at most 200. In
either endpoint strip, (2) instead requires \(w+a+2b\geq125\).

The [aggregate-survivor example](aggregate-survivor-25.md) has low
interval lengths \(a=8\), \(b=12\) and high diameter \(w=3\). It has
\(4w+3a+5b=96<250\), so (1) detects its failure of maximality. That
example is not a maximal-set witness. The inequalities here exclude
families with specified clustering; they leave unclustered terminal sets
and the full 25-site case open.
