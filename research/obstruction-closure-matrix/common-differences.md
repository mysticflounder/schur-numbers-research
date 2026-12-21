# Common differences and dense terminal sets

**PROVEN in Lean.** In a proper k-colouring of [1,n], a positive distance d
occurring between two sites of each colour other than a distinguished colour
must itself have the distinguished colour. The set of such common distances
contains no Schur triple, including doubled summands. The definitions and
theorems `Common`, `colour_eq_terminal` and `no_add` are in
[`CommonDifferences`](../../lean/ClassicalSchur/CommonDifferences.lean).

If three sites of colour p form an arithmetic progression with positive step
d, then neither d nor 2d has colour p. Consequently, when both step colours
are nonterminal, at most k−3 nonterminal colours have such a progression of
step d. Properness makes the colours at d and 2d distinct. This is formalized
as `nonterminal_progressions_card_le` and, for six colours, as
`six_colour_progressions_card_le_three` in the same file.

## Consequences for the dense family

Consider a hypothetical proper six-colouring whose terminal class is one of
the [19 sets Bₐ](dense-terminal-family.md). If d>0 and 2d<a, the sites d and
2d are nonterminal. Hence at most three of the five nonterminal colours can
each have three equally spaced sites of step d.

Moreover, suppose three distinct nonterminal colours each had a block of six
consecutive sites, anywhere in [1,546]. Each of the distances 1 through 5
occurs within each block, so those distances cannot have any of the three
block colours. All five distances are nonterminal because a≥110. That would
give a proper two-colouring of [1,5], which is impossible: if 1 has colour A,
then 2 has B, 4 has A, 3 has B, and 5 must differ from both A and B. This
excludes that assumed pattern; it does not exclude all colourings with Bₐ.

## A common-core reduction

For each a, the complement of Bₐ contains [1,109] and an interval of 219
consecutive sites [2a,2a+218]. Its induced Schur constraints are represented
by the normalized domain [1,109] ∪ [220,438], with the upper block translated
by 2a−220. Low-plus-low sums are at most 218, upper-plus-upper sums exceed
the upper block, and low-plus-upper constraints depend only on differences;
thus this translation preserves the induced triples.

An UNSAT certificate for a proper five-colouring of that normalized partial
domain would therefore exclude all 19 terminal sets. Bounded searches of this
common-core problem returned UNKNOWN, which gives no exclusion. The
[common-core record](common-core/README.md) contains the generator and replay
resources. Neither this reduction nor the progression bounds close `Large` or
S(6).
