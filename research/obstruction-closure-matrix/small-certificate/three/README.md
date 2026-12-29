# Three insertions into a class of 24 sites

29 December 2026.

**PROVEN in Lean**, in [`TerminalThree546`](../../../../lean/ClassicalSchur/TerminalThree546.lean).

| Statement | Theorem |
|---|---|
| Every sum-free set of 24 sites in [1,546] containing 546 admits three simultaneous insertions, all below 273 or all above 273 | `three` |
| A proper word through 546 with at most 24 terminal sites gives a proper word with 27 | `grow27` |
| If no proper word has more than 26 terminal sites, every proper word has 25 or 26, and at least 24 split pairs | `of_max26` |

The last statement takes the bound 26 as a hypothesis. It does not exclude a
proper word through 546, and S(6) = 545 remains open.

## The argument

Let B be a sum-free set of 24 sites containing 546, and let A be the other 23.
A site is free if it can be inserted on its own. Suppose that no three free
sites on one side of 273 can be inserted together.

* **Above 273.** Two free sites conflict only when their difference is in A.
  This conflict graph has no triangle, and by assumption no three independent
  vertices, so it has at most five vertices.
* **Below 273.** Select the largest free site x, discard every site that
  can no longer be inserted, and repeat. There are at most two selections.
  A site t is discarded on selecting x only when 2t = x, x + t ∈ A or x − t ∈ A.
  So, for one of the selected sites x, the free sites have total weight at most
  2(w(x) + w(x/2) + Σ w(|x − y|)) + max w(t), where the sum is over y ∈ A with
  y < 2x, the maximum is over t ≤ 136, and w(x/2) counts only for even x.

Every site of [1,545] other than 273 is free, a member of A, a complement
546 − x, half of an even member, a sum of two members or a positive difference.
The weight and the square-form bound of the
[size-25 certificate](../README.md) turn this into an integer inequality.
There is one price table for each block of 17 possible values of x.

## The tree

The [checker](../../../../lean/ClassicalSchur/TerminalThreeSound546.lean) uses the
cells and the splitting step of the size-25 certificate. It starts from one state for each
number 0 to 23 of members above 273. A state closes when the weighted inequality
fails for all 16 blocks, or when an interval above 273 has more than five sites
that nothing covers. The tree has 511 nodes: 94 weight tests, 386 interval tests
and 31 splits. The kernel evaluates it with `decide +kernel`.

To reproduce the generated data, with `$work` an existing scratch directory (the
last command overwrites `TerminalThreeData546.lean`):

```sh
uv run --no-project python -B three_tables.py > "$work/tables.txt"
c++ -std=c++20 -O3 search.cpp -o "$work/search"
"$work/search" "$work/tables.txt" "$work/tokens.bin" 8 12
uv run --no-project python -B emit.py "$work/tokens.bin" ../../../../lean
```

`emit.py` replays every test before writing. The Lean proof trusts none of
these programs. The [audit module](../../../../lean/ClassicalSchur/TerminalThree546Audit.lean)
prints the axioms: `propext`, `Classical.choice` and `Quot.sound`. An independent audit of the
original modules found no soundness defect, and `leanchecker` accepted them. The
copy here has the same tables and is adapted to this repository's definitions.
