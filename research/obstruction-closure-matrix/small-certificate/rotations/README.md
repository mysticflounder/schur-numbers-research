# From six split pairs to 75 terminal sites

**PROVEN on paper, conditional on the finite checks below, and not proved in Lean.** Suppose a proper word through 546 has
at most six split pairs. Then some proper word through 546 keeps its terminal sites and has at least 75 of them, 546
included. For at most four split pairs [the Lean proof](../few-sites/README.md) gives this without the programs here.

## The argument

Let A be the terminal sites below 546, k = |A| and D the members of A up to 271. Each member of A lies in a different
split pair, so k ≤ 6. If k = 6, then every split pair has a site in A. The pair {182, 364} is split, because
182 + 182 = 364, so A contains 182 or 364.

Let F be the sites above 273 that can enter the terminal class one at a time. With q members of A above 273, h members up to 136 and
τ(t) = t(t+1)/2,

|F| ≥ 272 − k(k+3)/2 + q + τ(h − q).

Sites of F can enter together exactly when no two of them differ by a member of D. Take a fraction j/m and w = ⌈3m/11⌉ with
w ≤ jd mod m ≤ m − w for every d in D. The sites x of F for which jx mod m lies in a fixed interval of w residues can enter
together, and averaging over the m intervals gives at least 3|F|/11 of them. That is enough for 75 terminal sites when such a
fraction exists. The one case below the uniform count, k = 6 and h = q = 0, needs no fraction: no difference
inside [274,409] or inside [410,545] is in D, and one of these halves has at least 123 sites of F.

## The finite checks

**EMPIRICALLY VERIFIED.** The programs use the 3,429 reduced fractions with 2 ≤ m ≤ 150 and 1 ≤ j ≤ m/2.
`exceptions.cpp` and `last.cpp` are two separate enumerations of the sum-free sets D for which no fraction works.
Their sorted outputs agree byte for byte.

| Members of D | Condition | Sets without a fraction |
|---:|---|---:|
| 4 | none | 0 |
| 5 | none | 12,332 |
| 6 | contains 182 | 511,261 |

A set with fewer than four members extends to a sum-free one with four, so it needs no separate check.
`witness.cpp` takes every remaining set A that these D allow and finds at least 74 − k sites that enter together.
It tests each resulting set directly. Ten cases use the explicit additions in `witnesses.txt`.

| k | Sets A checked | Sites added, at least |
|---:|---:|---:|
| 5 | 12,332 | 69 |
| 6 | 541,754 | 68 |

The recorded output is in [results.txt](results.txt). To repeat it, with GNU C++20 and `$work` an existing scratch directory:

```sh
for src in exceptions last witness; do g++ -std=c++20 -O2 "$src.cpp" -o "$work/$src"; done
export LC_ALL=C
"$work/exceptions" | sort > "$work/first"
"$work/last" | sort > "$work/second"
cmp "$work/first" "$work/second"
sha256sum "$work/first"
"$work/witness" witnesses.txt < "$work/first"
```

The SHA-256 of the sorted list is `8f5236252a43852ccfcc6784f90c9ffe85a5b10a7a22b0cf5b10c6ad2624b570`.
