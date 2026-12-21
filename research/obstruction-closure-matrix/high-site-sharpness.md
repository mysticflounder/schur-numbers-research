# Sharpness of the high terminal site bound

20 December 2026. This note gives a finite set example alongside
[`TerminalHigh546.high_of_maximal`](../../lean/ClassicalSchur/TerminalHigh546.lean),
which proves that every maximal sum-free subset of [1,546] containing 546
has at least one member in [274,545].

Let

    B = {1, 3, 5, …, 271} ∪ {544, 546}.

**PROVEN.** Then |B| = 136 + 2 = 138, and 544 is its only member in [274,545]. The set
is sum-free: two odd members sum to an even number at most 542, so their sum
cannot be 544 or 546. The only sum involving 544 that remains in [1,546] is
544+1=545, which is not in B; every sum involving 546 exceeds 546.

Every missing site is blocked from insertion. The missing even sites from
2 through 272 are blocked as follows. If z ≡ 2 mod 4, then z = 2(z/2), with
z/2 an odd member of B. If z is divisible by 4, then z = 1 + (z−1), and
both summands are odd members of B. For each missing even z from 274 through
542, write z = 271 + (z−271); both summands are odd members of B. The even
site 544 already belongs to B. The missing odd site 273 is blocked by
273+273=546. Each remaining missing odd z, from 275 through 545, is blocked
by z+(546−z)=546, where 546−z is an odd member of B between 1 and 271.
Thus B is maximal among sum-free subsets of [1,546].

The exhaustive checker [`check_high_site_witness.py`](check_high_site_witness.py)
checks the cardinality, endpoint, unique high site, sum-freeness, and every
single-site insertion. This is a terminal-set example only; it does not give
a proper six-colouring of [1,546] and therefore does not settle the `Large`
colouring obligation.

The argument and the finite check were independently reviewed.
