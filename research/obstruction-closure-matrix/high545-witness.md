# A 94-site terminal-set witness with high site 545

**EMPIRICALLY VERIFIED.** The explicit set in
[`high545-witness.py`](high545-witness.py) has 94 members, includes 546,
has 545 as its sole member in [274,545], and is a maximal sum-free subset of
[1,546]. The standalone checker tests every sum, including doubled summands,
and checks every one-site insertion. Run it from the repository root:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/high545-witness.py
```

This witness rules out a general lower bound of 138 for the size of a
maximal sum-free set containing 546 with exactly one site in [274,545]. It
does not supply a five-colouring of the complement or a proper six-colouring
through 546; it does not settle `Large`.
