# Lean certificate for the size-25 terminal exclusion

23 December 2026.

**PROVEN in Lean.** [`TerminalNoSmall546.small`](../../../lean/ClassicalSchur/TerminalNoSmall546.lean)
proves `TerminalTwo546.Small`. It rests on a statement about sets alone:
no inclusion-maximal sum-free subset of [1,546] containing 546 has exactly
25 members (`no_maximal_card_25`). No colouring, split count or rigidity
is assumed.

**PROVEN in Lean, conditional on `Large`.** `schurNumber_six_of_large`
gives S(6) = 545. `Large` remains open, so this does not settle S(6).

All of these depend only on `propext`, `Classical.choice` and `Quot.sound`
([checks](../../../lean/ClassicalSchur/TerminalSmall546Audit.lean)).

## The argument

Let B be a covered sum-free set of 25 members containing 546, and let A be
the other 24 members. B has a member in [274,545] by
[`high_of_maximal`](../../../lean/ClassicalSchur/TerminalHigh546.lean). The
midpoint 273 is not in A. Every other site of [1,545] is a member, a
complement 546 − x, half of an even member, a positive difference or a sum
of two members. Counting these occurrences with a weight w ≥ 0 gives a
necessary inequality.

Put Q = 10⁶ and take the integer table w(z) near Q(1 − cos θz), with
tan(θ/2) = 177/43680. The accuracy of the table is irrelevant. Lean only
checks that, with E = 2 and all 1 ≤ x ≤ y ≤ 545,

    Q(w(x+y) + w(y−x)) + 2(Q−w(x))(Q−w(y)) ≤ 2Q(Q+E).

A has at least eight odd members. Then for j = −1 and j = 0, with k = 2,

    8W − 4608(Q+E) − 2j²Q + 8kQ + 8O + 8R ≤ Σ_{x∈A} p_j(x),

where W is the total weight of [1,545] without 273, O is the weight of the
pair sums above 546, R is the weight of repeated sums of low members, and

    p_j(x) = 8w(x) + 8w(546−x) + 8w(x/2)[x even] ± 4w(2x) − 8j(Q−w(x)) + kQ[x odd],

with the plus sign for x < 273 and the minus sign for x > 273.

The certificate is a tree. A node records how many members lie in each of
several intervals, down to width 17. It is closed in one of two ways:

- the greatest possible right side is below the least possible left side, or
- some interval of sites cannot be covered by the available occurrences.

Otherwise one interval is halved, with a child for every division of its
members, or the node's lower bound for R is raised. That last step uses the
fact that close members of a set have many equal differences, and each
equal difference gives two representations of one sum.

## Lean modules

| Module (`lean/ClassicalSchur/`) | Content |
|---|---|
| `TerminalSmall546` | `NoMaximal25`, a statement about one set, implies `Small` |
| `TerminalTokens546` | the occurrence count for any natural-number weight |
| `TerminalInequality546` | at least eight odd members; the weighted inequality |
| `TerminalRepeats546` | repeated sums forced by close members |
| `TerminalData546` | tables as packed literals (generated) |
| `TerminalChecker546` | the tree checker, without Mathlib |
| `TerminalTables546` | kernel checks that every table entry is a valid bound |
| `TerminalSound546`, `TerminalRun546` | soundness of the tests and of a run |
| `TerminalTree546/S000` to `S059`, `All` | certificate shards (generated) |
| `TerminalNoSmall546` | `noMaximal25`, `small` and the two corollaries above |

A shard states that running its tokens turns one stack of open nodes into
the next. The first stack has one node for each number 1 to 24 of members
in [274,545], and the last stack is empty.

## Build and regenerate

From `lean/`:

```sh
lake build ClassicalSchur.TerminalSmall546Audit
```

A shard of 9,000 tokens takes about 12 s of CPU and 2.5 GB of memory. All
60 shards take 10 to 12 minutes of CPU.

To regenerate, from this directory with `$work` an empty directory. The last
command overwrites the generated Lean files.

```sh
uv run --no-project python -B tables.py > "$work/tables.txt"
c++ -std=c++20 -O3 search.cpp -o "$work/search"
"$work/search" "$work/tables.txt" "$work/tokens.bin"
uv run --no-project python -B emit.py "$work/tokens.bin" ../../../lean 9000
```

The tree has 509,498 nodes and 538,925 tokens: 253,259 weight tests, 168,304
interval tests, 87,935 splits and 29,427 repeat bounds. `emit.py` replays
every test before writing. The Lean proof trusts none of these programs.

## Audit

The proof was developed in a separate working repository, where an
adversarial audit found no soundness defect. `leanchecker` accepted the final
theorem, its supporting modules and all 60 shards, and `nanoda` 0.4.31
accepted the exported dependency closure, 9,218 declarations. Corrupted
tables and shards were rejected, and a separately written replay accepted all
tokens.

That audit covered the original modules. The copy here has the same tables
and shards. The bridge in `TerminalSmall546` was adapted to this repository's
definition of `Normal`, and `no_maximal_card_25` and
`schurNumber_six_of_large` were added. This copy is checked by the Lean
build and by the [library axiom audit](../../../lean/comparator/six/Audit.lean).
