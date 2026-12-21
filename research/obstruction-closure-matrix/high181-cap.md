# A conditional cap on high terminal sites

**PROVEN in Lean, conditional on `NoFive`.** In any proper six-colouring through
546, at most 181 sites of the terminal colour lie in [274,545]. Here
`NoFive` is the statement that no proper five-colouring through 161 exists;
it remains an open input in the public Lean blueprint. No terminal-saturation
assumption is needed for this cap.
The formal theorem is
[`TerminalHighCap546.high_card_le_181`](../../lean/ClassicalSchur/TerminalHighCap546.lean).

Under `NoFive`, [`terminal_in_scaled_prefix`](../../lean/ClassicalSchur/TerminalMultiples546.lean)
with d=1 gives a terminal site c in [1,161]. Let H be the terminal sites in
[274,545]. If x and x+c both belonged to H, c+x=x+c would be a monochromatic
sum. Thus H is an independent set of the graph on this 272-site interval
whose edges join sites c apart.

* If 1 ≤ c ≤ 90, partition the interval into c chains by residue modulo c.
  A chain of length n has at most ⌈n/2⌉ independent vertices, giving
  2|H| ≤ 272+c ≤ 362.
* If 91 ≤ c ≤ 136, the c pairs (274+i, 274+i+c), 0 ≤ i < c, are disjoint
  and lie in the interval. Hence |H| ≤ 272−c ≤ 181.
* If 137 ≤ c ≤ 161, the 272−c pairs (274+i, 274+i+c), 0 ≤ i < 272−c,
  are disjoint and lie in the interval. Hence |H| ≤ c ≤ 161.

The argument was independently reviewed. The cap alone leaves `Large` open.

## The equality case

**PROVEN, conditional on `NoFive`.** If a proper six-colouring through 546
has exactly 181 high terminal sites, then its entire terminal class is

    {91, 546} ∪ [274,364] ∪ [456,545].

To see this, use the terminal site c in [1,161] above. When c ≤ 89 the
chain bound gives |H| ≤ 180. For c=90 there are 88 chains of length 3 and
two of length 4; each contributes at most two sites, so |H| ≤ 180. The
pair bounds give |H| ≤ 180 for c ≥ 92. Thus c=91.

For step 91 there are 90 chains of length 3 and one pair {364,455}. An
independent set of 181 must contain both endpoints of every length-3 chain
and one endpoint of the pair. The site 455 cannot be terminal because
91+455=546. Hence H is exactly [274,364] ∪ [456,545].

Those sites together with 91 and 546 also exclude every other site in
[1,273] from the terminal class. Explicitly, the following identities use
members already in the class:

* For 1 ≤ z ≤ 89, z+(545−z)=545; for z=90, z+274=364.
* For 92 ≤ z ≤ 181, z+(456−z)=456; and 91+91=182.
* For 183 ≤ z ≤ 271, z+(545−z)=545; also 272+274=546 and 273+273=546.

Properness rules out each such z, proving the classification. This is a
necessary condition under `NoFive`; it does not construct a complementary
five-colouring or establish that equality occurs in a proper six-colouring.
The equality argument is an independently reviewed hand proof, separate from
the formal cap theorem.

**EMPIRICALLY VERIFIED.** The terminal set

    B = {91, 546} ∪ [274,364] ∪ [456,545]

has 183 sites, of which 181 are high. It is sum-free and saturated in
[1,546], and it meets each of the d=1, 2, 3 scaled-prefix hit conditions
that `NoFive` would impose. The checker
[`check-high181-witness.py`](check-high181-witness.py) verifies these claims:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/check-high181-witness.py
```

The witness shows that saturation together with those three necessary hit
conditions cannot lower the 181 cap. It does not supply a complementary
five-colouring or a proper six-colouring, and it is not a model of `NoFive`.
