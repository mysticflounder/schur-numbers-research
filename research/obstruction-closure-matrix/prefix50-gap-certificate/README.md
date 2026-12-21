# A fixed-prefix 219-site gap certificate

**EMPIRICALLY VERIFIED, conditional on the encoding.** In a proper
six-colouring of [1,546] whose first 50 colours, up to a global colour
permutation, are

    01020203030104220201040404110313040122420103214202

every 219 consecutive sites in [1,546] contain the sixth colour, the colour
not used in that prefix. Properness includes triples with repeated summands.

Consequently, under this fixed prefix none of the 19 terminal sets
[`Bₐ`](../dense-terminal-family.md) can be the colour class of 546. For those
sets, the first 50 sites avoid the terminal colour, so the unused sixth colour
would be the terminal colour. The interval [2a,4a−2] avoids Bₐ and has length
2a−1 ≥ 219. This conclusion does not exclude the family under other prefixes,
or prove `Large` or S(6).

A [partial five-colouring with a different prefix](../variable-prefix-gap.md)
shows that induced Schur constraints alone do not give the same gap exclusion
for every prefix; it is not a full six-colouring.

## Encoding and trust

The CNF assigns exactly one of five prefix colours to each of 219 abstract
consecutive sites. For every distance d from 1 through 50, if the prefix
assigns colour c to site d, the CNF forbids colour c at both ends of any gap
of length d. In a proper colouring such a pair, together with site d, would be
a monochromatic triple. Thus any 219-site interval missing the sixth colour
would satisfy the CNF, regardless of its position. The encoding deliberately
omits other Schur constraints, so UNSAT of these clauses suffices for this
gap exclusion. The encoding-to-colouring implication is a separate argument
from checking the LRAT certificate.

`generate.py` deterministically generates the 1,095-variable, 12,084-clause
DIMACS CNF using only the Python standard library. The compressed artifacts
use `gzip -n`; their uncompressed SHA-256 digests are:

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `prefix50.cnf` | 147,008 | `b8378abfac6db15daecc6cc2087ad9e86c06ab6270aeb68683f7246f1d3fe9b1` |
| `prefix50.lrat` | 37,403,626 | `818937e763ec5cb523055c977642edeea2ce55512ade86b6334fd7f270f39e2e` |

The binary LRAT was replayed with the CakeML `cake_lpr` proof checker from the
[CakeML project](https://github.com/CakeML/cakeml). The local ARM64 executable
used had SHA-256
`d23c413b1852eafd69d94e03bda1743e9c871c76f3ed600f735e8e0dfcf285a0`;
the executable itself is not included. Trust includes the checker, its
execution environment, and the argument connecting the CNF to colourings.

## Replay

From the repository root, with Python 3.8 or newer and a compatible `cake_lpr`
on PATH:

```sh
uv run --no-project python -B research/obstruction-closure-matrix/prefix50-gap-certificate/replay.py
```

The script decompresses into a temporary directory under `scratch`, checks
both uncompressed hashes, compares the regenerated CNF byte-for-byte, and
requires both exit status zero and exact checker stdout `s VERIFIED UNSAT`
followed by a newline. This output check is necessary because a failed check
can return zero. Temporary files are removed afterwards. Use `--checker PATH`
to select the executable and `--heap-size` to change its CakeML heap size.

To generate the CNF separately:

```sh
mkdir -p scratch
uv run --no-project python -B research/obstruction-closure-matrix/prefix50-gap-certificate/generate.py scratch/prefix50-generated.cnf
shasum -a 256 scratch/prefix50-generated.cnf
```
