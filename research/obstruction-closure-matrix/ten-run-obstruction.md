# A ten-run restriction for a terminal-free interval

**PROVEN by direct argument.** Suppose a proper
six-colouring through 546 has a first-50 prefix using only five nonterminal
colours, and an interval of 219 consecutive sites also avoids the terminal
colour. Then that interval has at least ten monochromatic runs. Here a run is
a maximal consecutive block of one colour within the interval.

**PROVEN in Lean.** The [small Schur bounds](../../lean-bounds/SchurBounds/Applications.lean)
`ClassicalSchur.small_schur_upper_bounds` give S(1) ≤ 1, S(2) ≤ 4,
S(3) ≤ 13 and S(4) ≤ 44. The run argument below is a hand proof.
It leaves the existence of such an interval and the `Large` case open.

## First occurrences and run lengths

The first 50 sites use all five nonterminal colours: otherwise they would give
a proper four-colouring of [1,50]. Order the five colours by their first
occurrences f₁ < ⋯ < f₅. Restricting to the prefix before the i-th colour
appears gives

    f₁ = 1,  f₂ ≤ 2,  f₃ ≤ 5,  f₄ ≤ 14,  f₅ ≤ 45.

Write f=f₅. A run of colour i has length at most fᵢ: a longer run contains
two sites of that colour at distance fᵢ, and those sites together with the
first occurrence fᵢ give a monochromatic Schur triple. This argument uses
only the prefix and these difference constraints; the 219-site interval may
occur anywhere within [1,546].

## Excluding at most nine runs

Assume the interval has at most nine runs. Call colour 5 the top colour and
let m be the number of its runs. Adjacent runs have different colours, so
m≤5. Each top run has length at most 45 and each other run at most 14.

* If m≤2, the total length is at most 2·45+7·14=188.
* If m=3, the total is at most 3·45+6·14=219. Equality would require six
  other runs all of length 14. They must all have colour 4, since the first
  three colours have run length at most 5. Six other runs placed around three
  top runs include two adjacent other runs, which cannot both have colour 4.
* If m=4, the other runs total at most 5·14=70, so the top runs total at
  least 149 and f≥38. The three internal gaps between top runs contain at
  most five other runs, so some gap consists of a single run of length g≤14.
  If its two neighbouring top-run lengths are L and R, the distances
  between those runs cover every integer in [g+1,g+L+R−1]. As f≥38>g,
  avoiding distance f forces L+R≤f−g≤44. The other two top runs total at
  most 90, contradicting their required total of at least 149.
* If m=5, there are exactly four other runs, each separating two top runs.
  They total at most 56, so the top runs total at least 163 and f≥33. Each
  gap has length g≤14, so the same difference argument bounds the sum of
  each adjacent pair of top-run lengths by f−g≤44. Two disjoint pairs plus
  the remaining top run total at most 44+44+45=133, a contradiction.

Thus at most nine runs cannot cover the interval. This is a necessary
condition under the stated assumptions, not a full colouring exclusion.
