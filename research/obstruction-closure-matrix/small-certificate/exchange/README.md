# Exchangeable terminal sites at largest size 27 to 32

29 December 2026.

**PROVEN in Lean**, in [`TerminalExchangeWords546`](../../../../lean/ClassicalSchur/TerminalExchangeWords546.lean).

| Statement | Theorem |
|---|---|
| An inclusion-maximal sum-free subset of [1,546] with 546 in it and 27, 28, 29, 30, 31 or 32 members has at least 18, 16, 14, 12, 9 or 2 loose sites | `loose_card` |
| If K is the largest number of terminal sites in a proper word through 546 and some word attains it, then some word attaining it has that many loose sites, and each of them is blocked in all five other classes of the word, and again after every exchange at it | `blocked_sites` |

A site x < 546 of S is *loose* if some set Y outside S makes (S − x) ∪ Y sum-free,
where Y is one site above x or has two sites. "Blocked after the exchange" means: for
every colouring of [1,546] − (S ∪ Y) in five sum-free classes, no class stays sum-free
when x is added.

The second statement assumes that a proper word through 546 exists. Neither
statement excludes such a word, and S(6) = 545 remains open. The first statement does
not say that a maximal set of each size exists.

## The argument

Let A be S without 546, and let J ⊆ A contain every loose site. For a set M let
T(I, M) count the members, complements 546 − x, halves, doubles, sums and positive
differences of M that lie in the interval I. For I = [l, r] with 274 ≤ l and r ≤ 545,

2|I| ≤ T(I, A) + T(I, J) + 2v,

where v is the number of members of A − J above 273. The two terms T count
every site of I at least twice in all, with two kinds of exceptions: a member of A − J itself,
and a site outside S whose only blocking occurrence is a difference y − a with y in A − J.
There are at most v of each kind, since two exceptions with the same y could replace y
together, and y would be loose. For every interval in [1,545], T(I, A)
is at least the number of sites of I other than 273. Both inequalities are in
[`TerminalExchange546`](../../../../lean/ClassicalSchur/TerminalExchange546.lean).

Suppose J has 17, 15, 13, 11, 8 or 1 members for |S| = 27, ..., 32. A state records
how many members of A and of J lie in each cell of a partition, and v. Bounds for T from
the cells turn each inequality into a test that can close the state. Otherwise
one cell of A or of J is split. The run starts from all distributions over
[1,136], [137,272] and [274,545], and closes every state. So there are more loose
sites than that.

For the statement about words, take a word with the most terminal sites and, among
those, the largest sum of terminal sites. If a loose site x were not blocked after an
exchange, moving x to the class with room would give a word with more terminal sites or a
larger sum.

## The certificates

| Size | Members of J | Starting states | Tokens | Shards |
|---:|---:|---:|---:|---:|
| 27 | 17 | 292 | 115,767 | 15 |
| 28 | 15 | 28 | 11,376 | 2 |
| 29 | 13 | 17 | 8,931 | 2 |
| 30 | 11 | 215 | 152,486 | 20 |
| 31 | 8 | 215 | 190,528 | 24 |
| 32 | 1 | 4 | 269,581 | 34 |

The kernel evaluates the shards with `decide +kernel`. To reproduce those of size 27, with
`$work` an existing scratch directory (the last command overwrites them):

```sh
c++ -std=c++20 -O3 -ffast-math search.cpp -o "$work/search"
"$work/search" bounds.txt 27 17 1 32 8 2 8 2 0.02 1500000 1111 "$work/27.bin"
uv run --no-project python -B emit.py "$work/27.bin" ../../../../lean 27 17 8000
```

For the other sizes, replace 27 and 17 by the size and the number of members of J in the
table. `emit.py` replays every test before writing. The Lean proof trusts neither program. The
[audit module](../../../../lean/ClassicalSchur/TerminalExchange546Audit.lean) prints the
axioms: `propext`, `Classical.choice` and `Quot.sound`. An independent audit of the original
modules found no soundness defect. The part of `blocked_sites` about the classes of the word
itself was added after the audit.
