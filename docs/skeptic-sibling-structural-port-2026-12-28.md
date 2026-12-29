# Math Skeptic Audit: sibling structural Lean ports

**Date:** 2026-12-28

**Verdict:** CERTIFIED for the claims and Lean modules listed below

**Claims audited:** 8 groups, containing 52 exported theorems

The source is the research checkout at `53027f8accf18a19260fa3a69796bcb203b1ba66`. The destination is the sibling `schur-numbers` Lean library. Separate negative and positive reviews inspected the statements and their hypotheses. The destination build of all eight modules and `ClassicalSchur` passed. Its `ClassicalSchur/StructuralPortAxiomAudit.lean` runs `#print axioms` for the 52 public theorem declarations and reported no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`. No theorem depends on `sorryAx` or `Lean.ofReduceBool`. The finite modulus-13 enumeration uses kernel `decide`.

The port copies seven modules from the research source. `LocalCountingBlockers` instead imports the sibling library's existing `EjectionConstraints` and `InsertionPackingOptimality` definitions and packing bound, and retains the two Hamming theorem statements and proofs. Independent comparison found the reused definitions and packing theorem have the same statements and proof bodies as the corresponding research source, apart from namespace notation.

## Claim ledger

| Source | Claim and limiting hypotheses | Supported label | Verdict |
| --- | --- | --- | --- |
| [StepBall](../lean/ClassicalSchur/StepBall.lean) | Translate deficits, signed-slot counting, walk overlap, lower bounds and homomorphism-fibre bounds. The walk bounds retain the stated use and miss budgets and nonempty-set hypotheses; indexed slots count multiplicity. | PROVEN — Lean-formalized | OK |
| [LocalCountingProduct](../lean/ClassicalSchur/LocalCountingProduct.lean) | The polynomial counts words chosen independently from finite lists by Hamming distance. Its product form requires the reference entry to belong to each list; coefficient counting has no such requirement. | PROVEN — Lean-formalized | OK |
| [LocalCountingComponents](../lean/ClassicalSchur/LocalCountingComponents.lean) | Products and branch sums follow under the displayed Cartesian-product or injective/surjective splitting and additive-cost hypotheses. The results do not assert an unspecified colouring problem decomposes. | PROVEN — Lean-formalized | OK |
| [LocalCountingRadius](../lean/ClassicalSchur/LocalCountingRadius.lean) | A ball of radius strictly below every reference-colour class size has at most one representative from each renaming orbit. Count statements concern the quotient-map image; the restricted result accepts an arbitrary predicate. | PROVEN — Lean-formalized | OK |
| [LocalCountingBlockers](../lean/ClassicalSchur/LocalCountingBlockers.lean) | The two ported Hamming bounds require the displayed insertion packing, an actual change at the insertion site, and sum-freeness of the final destination class. The exclusion also assumes the radius bound. | PROVEN — Lean-formalized | OK |
| [CommonDifferences](../lean/ClassicalSchur/CommonDifferences.lean) | For a proper colouring, common in-range positive differences have the distinguished colour and exclude Schur triples. The progression count additionally assumes both step colours are nonterminal. | PROVEN — Lean-formalized | OK |
| [SignedResidue13](../lean/ClassicalSchur/SignedResidue13.lean) | The finite check covers the 64 subsets of six representatives modulo 13, subject to its nonempty and disjointness assumptions. | PROVEN — Lean-formalized, finite scope | OK |
| [HalfSumset](../lean/ClassicalSchur/HalfSumset.lean) | The sum-coverage theorem applies to finite additive groups, including noncommutative groups; the row results retain their prohibition, large-row and modulus-13 hypotheses. | PROVEN — Lean-formalized | OK |

## Findings

Neither review found a mathematical overclaim or an understated claim requiring relabeling. The following scope distinctions matter when using the modules:

- Independent lists or components must be supplied; the product formulas do not by themselves count proper Schur colourings.
- The radius count concerns represented orbits. Interpreting an arbitrary predicate as a property of an entire orbit additionally requires renaming invariance.
- The common-difference and terminal-colour results do not remove their properness or nonterminal-colour hypotheses.
- The modulus-13 check is finite and does not establish the same numerical claim for other moduli. None of these ports closes the S(6) upper-bound obligation.

## Lean sorry graph and label drift

The destination axiom audit did not find a `sorryAx` dependency in any of the 52 exported theorems. The review did not change any mathematical statement or project status label. Existing related results in the sibling library do not remove the explicit hypotheses of the ported statements.
