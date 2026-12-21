# Coverage bounds for saturated terminal sets

**PROVEN, independently audited hand proof.** Let A be a saturated sum-free
subset of [1,546] containing 546. Put k=|A|,
h=|A∩[274,545]|, m=k−1−h, let E be the number of even elements of A, and
put o=k−E. Then

    546−k ≤ C(k,2) + C(m+1,2) + mh + E,
    273−o ≤ 2oE + E.

In particular, k=26 forces h≤16, and k=25 forces h≤13. These results use
saturation and sum-freeness, without `NoFive`; they do not close `Large`.

**PROVEN in Lean for proper saturated six-colour words.**
[`TerminalCoverageRefined546.high_low_capacity`](../../lean/ClassicalSchur/TerminalCoverageRefined546.lean)
formalizes the first inequality in doubled form for the terminal class.
The same module proves `highs_card_le_13_of_card_eq_25` and
`highs_card_le_16_of_card_eq_26`. These declarations passed single-file
checks, the integrated library build, an independent standard-axiom check,
and the comparator axiom audit. The general finite-set statements
above retain the hand proof below.

The new `high_card_quadratic` theorem proves
`h(h+1)+1098 ≤ 2k²+2k` for proper saturated six-colour words with k≤35.
`high_card_table` proves the bounds in the table below for such words with
25≤k≤31. Both new declarations passed a single-file Lean check, independent
source and standard-axiom review, the integrated library build, and the
comparator axiom audit. Their scope is the terminal class of a
proper saturated word, while the hand proof above applies to any saturated
sum-free set satisfying the stated hypotheses.

## Counting blockers

The site 273 is absent, since 273+273=546. The remaining elements of A are
546, h high sites in [274,545], and m low sites in [1,272]. Saturation means
that adding any missing site creates a Schur triple. Such a site is a positive
difference of two elements of A, a sum of two elements of A, or half of an
even element of A. The counts below may overlap; they are upper bounds.

There are at most C(k,2) positive differences. A sum within [1,546] cannot
use 546 or two high elements, so there are at most C(m+1,2) low-low sums
(including doubles) and mh low-high sums. At most E sites are halves of even
elements. Covering all 546−k missing sites gives the first inequality.

There are 273 odd sites in [1,546], of which o are in A. An odd difference
or odd sum requires one odd and one even member of A; there are at most oE
of each. An odd missing site blocked as a half requires an even member of A,
giving at most E more. This covers the 273−o missing odd sites and gives the
second inequality.

## Size 26 and size 25

For k=26, the first inequality has left side 520. If h≥18, then m=25−h≤7,
and C(m+1,2)+mh≤154. Since E≤26, its right side is at most
325+154+26=505, a contradiction. If h=17, m=8, and the same inequality
requires E≥23. Then o≤3, so 2oE+E≤7·26=182, whereas 273−o≥270. The odd-site
inequality is impossible. Thus h≤16.

For k=25 and h≥14, m=24−h≤10 and
C(m+1,2)+mh≤195. The first inequality would give
521≤300+195+E≤520, a contradiction. Thus h≤13.

## Other class sizes

Enumerating the two inequalities over integer h≥0 and 1≤E≤k, with
m=k−1−h≥0 and o=k−E, gives these upper bounds. The table records necessary
conditions only; it does not assert that any listed value is attained. This
table is a hand consequence for the general finite-set setting; the separate
Lean table theorem has the proper saturated-word hypotheses stated above.

| k | Upper bound on h |
|---:|---:|
| 25 | 13 |
| 26 | 16 |
| 27 | 19 |
| 28 | 22 |
| 29 | 24 |
| 30 | 27 |
| 31 | 29 |
