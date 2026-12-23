# Saturated terminal sets of sizes 25 and 26

**The SAT status is UNKNOWN.** This folder contains a formula generator and
small-instance controls; it does not contain an UNSAT certificate or a SAT
witness for the 546-site instance. An inconclusive or interrupted solver run
does not establish an exclusion.

**PROVEN in Lean.** Size 25 is excluded separately by a
[kernel-checked certificate](../small-certificate/README.md). Only size 26
remains open here.

For positive integers `n` and bounds `0 ≤ minimum ≤ maximum ≤ n`, the formula
asks for a sum-free, inclusion-maximal subset of `[1,n]` containing `n`, with
size in the specified inclusive range. The target `n=546`, `minimum=25`,
`maximum=26` covers both sizes in one instance. No restriction on high or low
sites, split counts, or complementary colors is imposed. A SAT model would be
a terminal-set witness, not a six-coloring of `[1,546]`.

The independently reviewed [strengthened formulation](strengthened/README.md)
adds necessary profile constraints: the high-site caps are hand-proved for
arbitrary maximal sum-free sets, and the overlap bound is Lean-proved at
finite-set scope. Its status is also UNKNOWN; it has no completed proof or
witness and assumes no coloring of the complement.

## Encoding

Variable `x_i` means `i` is in the set. The formula requires `x_n`, constrains
the size using sequential counters, and forbids `x_a ∧ x_b ∧ x_(a+b)` for
every `1 ≤ a ≤ b` with `a+b ≤ n`. In particular, doubled summands are
included.

For each site `z`, a clause requires `x_z` or a blocker for inserting `z`:

* `x_(2z)` when `2z ≤ n`, for the triple `z+z=2z`;
* `x_(z/2)` when `z` is even, for two equal existing summands;
* a witness variable for each distinct pair of existing sites summing to `z`
  or differing by `z`.

Each pair witness implies both of its members. Difference pairs containing
`z` are omitted because they cannot block insertion of an absent site. These
constraints allow a witness assignment whenever the represented set is
sum-free and maximal; conversely, any satisfying assignment gives a blocker
for every absent site. The encoding adds no symmetry reductions.

## Generate and check

From the repository root, with Python 3.11 or newer and `python-sat==1.9.dev27`:

```sh
uv run --no-project --with 'python-sat==1.9.dev27' python -B research/obstruction-closure-matrix/saturated-terminal-sat/check.py
mkdir -p scratch/saturated-terminal-sat
uv run --no-project --with 'python-sat==1.9.dev27' python -B research/obstruction-closure-matrix/saturated-terminal-sat/generate.py --n 546 --min-size 25 --max-size 26 --output scratch/saturated-terminal-sat/k25-26.cnf
shasum -a 256 scratch/saturated-terminal-sat/k25-26.cnf
```

The target generated with the pinned package has 249,859 variables and 573,700
clauses. Its SHA-256 is
`f9fba22a1a1d56e7c8f867ee25bbeb7ea9350a80fe30901a655b2437068acffe`.
The checks compare the CNF against an independently written set predicate on
26,622 fixed assignments for `n=1..10`, including all size ranges through
`n=8`; 395 assignments satisfy the predicate. They also directly check two
known maximal sets of sizes 138 and 218 for `n=546`, without submitting those
real-size sets to the SAT solver.

## Bounded solver run

On 20 December 2026, CaDiCaL 3.1.0 was run on the target CNF with these
arguments from the repository root:

```sh
cadical --lrat -t 600 scratch/saturated-terminal-sat/k25-26.cnf scratch/saturated-terminal-sat/k25-26.lrat
```

The solver executable had SHA-256
`6377a228e82d11effcc26a988d7db830f330fa310ec0aeb1f066abb583b0340e`.
It reached the 600-second real-time limit, printed `c UNKNOWN`, and exited 0;
there was no SAT or UNSAT verdict. A separate supervisor sampled resident
memory every 0.5 seconds and would have killed the process above 4 GiB; the
largest sample was 650,544 KiB. That sampled guard is not part of the command
above and is not a hard memory limit. The run produced no completed proof;
its incomplete trace is kept locally and is not included here.

A future UNSAT claim requires independent review of the encoding, a complete
proof for the exact CNF, and independent proof-checker replay. The replay
should verify artifact hashes, and `cake_lpr` must return exit status zero
and exact stdout `s VERIFIED UNSAT`. A future SAT claim requires independent
checking of the decoded set against the original conditions.
