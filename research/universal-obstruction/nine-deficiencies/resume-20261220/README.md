# Five-label census: resumed exclusions, 20 December 2026

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
parity, two-good and diagonal rules, the five-residue bound, the census
and the recorded finite checks.** In the nine-noncentral-deficiency case
with at most three odd deficiencies and exactly five available labels,
44 of the 81 shapes left open by the [18 December first pass](../README.md#five-available-labels)
have additional checked exclusions. Those 44 shapes contain 1,572 census
assignment words. The remaining 37 shapes contain 17,264 words and have
status UNKNOWN, which is not an exclusion.

Together with the previously reported 1,236 exclusions, this gives 1,280
of the 1,317 listed eleven-site shapes, conditional on the earlier checks
and the census and projection assumptions. The resumed replay did not
recertify the earlier exclusions or establish completeness of the census.
It does not close the full row or the S(6) upper bound.

## Replay and receipts

An independent replay reconstructed the exact DIMACS inputs for all 44
new exclusions and checked each archived LRAT certificate against the
byte-identical reconstructed input. It checked the frontier bookkeeping
against all 1,317 census keys and 30,039 assignment words. The five batches
had the following results; the last batch retried four shapes already in
the earlier batches, so the batch sizes sum to 85, not 81.

| Batch | Verified | Total attempted |
|---|---:|---:|
| [tight-fast-timeouts](tight-fast-timeouts.replay) | 36 | 53 |
| [tight-final-chunk](tight-final-chunk.replay) | 0 | 21 |
| [tight-long-20261220](tight-long-20261220.replay) | 3 | 3 |
| [tight-rest-20261220](tight-rest-20261220.replay) | 2 | 4 |
| [tight-fresh-20261220](tight-fresh-20261220.replay) | 3 | 4 |

Each verified receipt records the shape key, formula SHA-256, LRAT
SHA-256, word count, variable count, clause count and normalized sites.
The [frontier ledger](frontier.tsv) records the final status, key, word
count, sites and last batch for each of the 81 shapes. These small receipts
identify the checked inputs and outcomes; they are not certificates.

The replay used the same checker family, `cake_lpr`, as the original run,
but a different ARM binary (SHA-256
`d23c413b1852eafd69d94e03bda1743e9c871c76f3ed600f735e8e0dfcf285a0`)
in place of the pinned Linux binary (SHA-256
`688e465d65451c089fb6509785b4e929e8725d81e3cb1d689b3ec5c600f96ea9`).
This is an independent execution, not an independent checker implementation.
The replay required both exit code zero and the exact `s VERIFIED UNSAT`
output. A truncated-certificate negative check failed with no success line
even though the checker returned zero.

The original [reconstruction script](replay.py) has SHA-256
`585dba59d818af4f481d36f3fa79b1606eb75376d3410c29819a9556c36b6049`;
the local replay changed only its pinned checker digest. The
[ledger script](ledger.py) reconciles the prior results, batch manifests,
receipts and census. Assertions must be enabled when running these scripts.
The 2.7 GiB compressed replay archive has SHA-256
`fc66ed220c43a34aea6307433691d35d6c7b87913d4b4249f1ba10ca47cf6c2d`.

**The full archive, CNFs and LRAT certificates are not included or publicly
accessible here.** Consequently these receipts and scripts do not permit
independent proof replay from this repository alone. Replay also needs the
archive's batch keys, formula metadata and receipts, solver/checker logs,
the exact augmented CNFs and LRATs, the pinned `pivot-audit.py` encoding
dependency, the census and uncompressed assignment data, the prior ledger,
and a suitable checker. The public [census materials](../README.md#five-available-labels)
provide some of these inputs, but not the missing proof archive. A checked
LRAT establishes unsatisfiability of its exact CNF; connecting that CNF to
the mathematical exclusion additionally relies on the encoding and the
stated projection and census assumptions.
