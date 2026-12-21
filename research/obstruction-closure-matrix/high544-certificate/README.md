# The sole high site 544: terminal-set certificate

20 December 2026. **EMPIRICALLY VERIFIED, conditional on the encoding.**
The included CNF and binary LRAT certify the absence of a set B with all of
the following properties:

* B is a sum-free subset of {1, …, 546}, including doubled summands.
* B is inclusion-maximal among such sum-free subsets.
* 546 belongs to B, and 544 is its only member in [274,545].
* B has at most 137 members.

The terminal-set [example](../high-site-sharpness.md) has 138 members and
meets the other properties. Neither the example nor the exclusion asserts
that a complementary five-colouring exists; this certificate does not close
`Large` or S(6).

**EMPIRICALLY VERIFIED, conditional on the encoding.** Three additional
certificates cover the same terminal-set conditions with 544 replaced by
540, 542, or 543, and with the size bound changed to at most 26. These are
three individual high-site cases, not a census of the other sites.

## Encoding and evidence

Variable x means x ∈ B. The formula requires 546, requires 544, imposes
exactly one site in [274,545], and imposes at most 137 members. It forbids
each x+y=z triple, including x=y. For each site z, it requires either z ∈ B
or a sum, difference or half blocker; auxiliary variables imply both members
of their blocker pair. Thus a valid maximal sum-free B extends to an
assignment of the formula. The formula contains 279,618 variables and
633,764 clauses. The supplied LRAT establishes UNSAT for these exact clauses;
the encoding-to-set link is separate from LRAT checking.

The uncompressed CNF is 10,700,567 bytes with SHA-256
`85d10843206a95e464bbb75f350e02cb0fb6084b4975707964f04381afcf8948`.
The uncompressed LRAT is 8,386,205 bytes with SHA-256
`2ab63571844cc199574ed86686aaef72fcaa0490f97f2219f0cf5f2bf074282b`.
The checked local CakeML `cake_lpr` executable was ARM64, SHA-256
`d23c413b1852eafd69d94e03bda1743e9c871c76f3ed600f735e8e0dfcf285a0`.
That identifies the checker used; it does not provide the checker executable.

## Replay

From the repository root, with Python 3.11 or newer and a compatible
`cake_lpr` on PATH:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/high544-certificate/replay.py
```

The replay decompresses into `scratch`, checks both SHA-256 digests, requires
the checker exit status to be zero **and** its complete standard output to be
`s VERIFIED UNSAT`, and removes the temporary files. The output check matters:
this checker has returned status zero for an invalid truncated proof.

Replay all four cases, including regenerating the three pilot CNFs, with the
pinned generator dependency:

```sh
uv run --no-project --with 'python-sat==1.9.dev27' python -B research/obstruction-closure-matrix/high544-certificate/replay.py --case all
```

The pilot CNFs are regenerated instead of included: their exact uncompressed
SHA-256 digests and the corresponding uncompressed LRAT digests are recorded in
`manifest.json`. The replay checks each regenerated CNF digest before using
its LRAT. Use `--case 540`, `--case 542`, or `--case 543` to replay one pilot.

The CNF can be regenerated with the pinned package:

```sh
mkdir -p scratch
uv run --no-project --with 'python-sat==1.9.dev27' python -B research/obstruction-closure-matrix/high544-certificate/generate.py --max-size 137 --output scratch/high544-generated.cnf
shasum -a 256 scratch/high544-generated.cnf
```

The generator uses Python's set iteration for integer pairs, matching the
original run. If a different runtime emits a different clause order, its
output needs its own certificate; compare the digest before using this LRAT.
