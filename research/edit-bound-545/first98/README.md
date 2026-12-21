# Fixed-prefix obstructions through site 98

**EMPIRICALLY VERIFIED:** each of the 23 locked patterns in
[`LockedData545.lean`](../../../lean/ClassicalSchur/LockedData545.lean) has a
set of prescribed colours among its first 98 sites that cannot extend to a
proper six-colouring of sites 1–546. The certificate replay below uses the
ordinary constraint that no monochromatic `a + b = c` is permitted, including
`a = b`. A global permutation of the six colours is allowed when matching a
locked pattern to a certificate.

The claim concerns these 23 fixed patterns. It does not classify arbitrary
six-colourings, close the Large obligation, or establish the desired Schur
number. This is a standalone computational replay, not a Lean theorem. The
existing [Lean prefix result](../prefix.md) has its own stated scope.

## Replay

From the repository root, with `uv` and Python available, run:

```sh
uv run --no-project python -I -B research/edit-bound-545/first98/check.py
```

The checker uses only Python's standard library. It reads the 23 pattern
definitions and `cores` list directly from the public Lean source, verifies
each one has 545 entries, and searches for a single colour permutation matching
all fixed sites in a certificate mask through site 98. The mapping is by the
same ID except 2 → 1, 16 → 10, and 19 → 7. Thus 20 masks cover the 23 public
patterns. Sites after 98 are unrestricted at the start of every replay.

Fourteen masks use flat deduction traces and four use nested traces. The
checker validates each used deletion against a monochromatic Schur equation
and checks each used failed-literal branch reaches contradiction. It does not
trust a stored closed status to establish contradiction. For masks 5 and 23,
it independently propagates all ordinary singleton consequences and uses the
stored preorder pivot sites only as branching hints; it checks every currently
available colour in every branch and consumes every supplied pivot. For mask
23, propagation leaves exactly colours 1, 3 and 5 at site 99; all three
branches are replayed. No site 99 colour is an input assumption for the final
claim.

The checker also tests propagation on all nonempty two-colour domain
configurations on five sites against exhaustive proper-colouring enumeration,
and exercises ordinary, doubled-summand and malformed deduction witnesses.
Successful completion prints `PASS: all 20 first-98 masks refuted through site
546`. Python assertions are not used for certificate acceptance.

## Provenance

The ten files in `data/` are copied byte-for-byte from private repository
commit `a5eea6b43`, under
`docs/audits/s6-rare-continuation-2026-12-20/guards/`: `products/merged.tsv`
and the nine files under `early/` with the same basenames. `data/SHA256SUMS`
records their SHA-256 hashes. The source's 546-character masks use `6` for a
free site. The standalone checker deliberately ignores every entry after site
98, including in the pivot source files; it directly checks the public Lean
patterns instead of relying on a private generated pattern table.

The 20 masks and trace data do not include a proof that the 23 patterns cover
all proper six-colourings or a reproduction of any separate historical census.
