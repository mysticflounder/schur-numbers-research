# A relaxed common-core witness

**EMPIRICALLY VERIFIED.** The two explicit words in
[`check-relaxed-common-core.py`](check-relaxed-common-core.py) assign five
colours to all 328 sites in [1,109] ∪ [220,438]. All 17,876 mixed Schur
triples and all 625 low-only triples whose sums are at most 50 are properly
coloured, including repeated summands.

The same assignment has **92 monochromatic low-only triples** with sums in
[51,109]. It is therefore not a proper colouring of the common core, nor a
full six-colouring; the [common-core problem](common-core/README.md) remains
UNKNOWN. The witness only shows that removing those later low-only constraints
leaves a satisfiable relaxation.

The checker also translates the upper interval to [2a,2a+218] for each
110≤a≤128. It verifies that each translated domain avoids the corresponding
terminal set Bₐ and that all induced triples are preserved. The same 92
violations remain, so none of these translations is a proper colouring.

Run from the repository root with Python 3.8 or newer:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/check-relaxed-common-core.py
```
