# A variable-prefix partial colouring with a 219-site gap

**EMPIRICALLY VERIFIED.** The explicit witness in
[`check-variable-prefix-gap.py`](check-variable-prefix-gap.py) assigns five
colours to the partial domain [1,50] ∪ [220,438]. The upper interval has 219
consecutive sites and the checker finds no monochromatic Schur triple whose
three sites lie in the domain, including triples with repeated summands.

This shows that the [fixed-prefix gap exclusion](prefix50-gap-certificate/README.md)
cannot be extended to an arbitrary prefix using only Schur constraints
induced on this partial domain. The witness does not colour the remaining
sites, and neither a proper six-colouring of [1,546] nor an extension of this
partial colouring is claimed. It does not settle `Large` or S(6).

Run from the repository root:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/check-variable-prefix-gap.py
```

The standalone checker enumerates unordered pairs with repetition and checks
each triple whose sum also lies in the domain. It verifies 269 sites and
10,300 induced triples; no solver or external witness file is required.
