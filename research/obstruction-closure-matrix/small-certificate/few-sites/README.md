# Growth of the terminal class when few pairs are split

29 December 2026. A pair {x, 546 − x} is *split* when its two sites have different colours. The *terminal class* of a
proper word through 546 contains the sites with the colour of 546, 546 included.

**PROVEN in Lean.** From a proper word through 546 one obtains another one that keeps all its terminal sites and has

| Assumption on the first word | Terminal sites of the second | Theorem |
|---|---|---|
| at most four terminal sites below 546 | at least 75 | [`of_few_sites`](../../../../lean/ClassicalSchur/TerminalFewSites546.lean) |
| at most four split pairs | at least 75 | [`of_four_splits`](../../../../lean/ClassicalSchur/TerminalFewSites546.lean) |
| at most six split pairs | at least 46 | [`of_six_splits`](../../../../lean/ClassicalSchur/TerminalSixSplits546.lean) |

For at most six split pairs a [paper argument with a computation](../rotations/README.md) gives 75. That
bound is not proved in Lean. None of these statements excludes a word through 546, and S(6) = 545 remains open.

## The argument

Let A be the terminal sites below 546, with p members up to 272, h of them up to 136, and q members above 273. Each
member of A lies in a different split pair, so A has at most as many members as there are split pairs. Adding a set Y to
the terminal class gives a proper word when the enlarged class is sum-free, since the other classes only lose sites.

At least 272 + h(h+1)/2 − q − p − p(p+1)/2 − q(p+h) sites above 273 can enter one at a time (`high_card`). Such sites can
enter together when no two of them differ by a member of A (`together`).

*Four sites.* Suppose w ≤ jd mod m ≤ m − w for every member d ≤ 271 of A. Then the free sites x with jx + t mod m < w
can enter together for each shift t, and some shift gives at least the share w/m of all free sites (`rotate`). A finite
certificate shows that every sum-free A with at most four members has such m, j and w with w/m above
69/258, 69/259, 69/260, 69/262 or 69/268 for h = 0, 1, 2, 3, 4. That suffices for 75 terminal sites.

*Five and six sites.* Join two free sites when their difference is in A. This graph has no triangle, because A is
sum-free. By induction, more than 2, 5, 8, 13, 19, 26 vertices contain 2, 3, 4, 5, 6, 7 vertices with no edge
between them. The smallest vertex has at most p neighbours. Taking the smallest vertex repeatedly and then using the
induction gives 40 new sites for five members and 39 for six. When A has six members up to 272 and at most two of them up to 136, the
same argument is applied to one of the halves [274,409] and [410,545], where all differences are at most 135.

## The certificate

A state has four entries in cells, where 272 also stands for "no site", since no two sites of [274,545] differ
by 272. A token names a pattern (m, j, w) and splits the state by the first cell with an entry outside its good set, or
removes sums, differences and halves of known entries.

| h | Tokens | Patterns | Shards |
|---:|---:|---:|---:|
| 0 | 17,776 | 2,573 | 3 |
| 1 | 103,201 | 3,175 | 18 |
| 2 | 145,327 | 3,186 | 25 |
| 3 | 92,639 | 2,975 | 16 |
| 4 | 110,795 | 1,915 | 19 |

The kernel evaluates the shards and the pattern tables with `decide +kernel`. To reproduce those for h = 0, with `$work` an
existing scratch directory (the last command overwrites them):

```sh
g++ -std=c++20 -O3 cover.cpp -o "$work/cover"
"$work/cover" 0 150 1.0 3000000 "$work/tok0"
uv run --no-project python -B emit.py "$work/tok0" ../../../../lean 0 6000 400
```

For the others, replace 0 by h in the three places. The Lean proof trusts neither program. The
[audit module](../../../../lean/ClassicalSchur/TerminalFewSites546Audit.lean) prints the axioms: `propext`,
`Classical.choice` and `Quot.sound`.
An independent audit of the original modules found no soundness defect.
