# Math Skeptic audit of the local counting theorems

The four claims in [local-counts](../research/local-counts/README.md)
were reviewed against their Lean statements.

| Claim | Verdict | Scope |
| --- | --- | --- |
| Small-radius counting | PROVEN in Lean | Uniqueness, nearest distance and the count of represented colour-renaming orbits hold for any additional word predicate. |
| Independent lists | PROVEN in Lean | The polynomial and coefficient formulas count actual list selections. Applying the formula to proper words requires every selection to be proper. |
| Disjoint blockers | PROVEN in Lean | An explicit packing gives the radius bound, including both singleton cases. No greedy algorithm is formalized in this module. |
| Component multiplication and branch addition | PROVEN in Lean | Assignments on disjoint sums split into independent local choices, with additive costs. Branches partition the finite assignments. |

The review checked the stated hypotheses and mathematical scope. The proofs
do not certify the Python counter, its graph construction, propagation,
truncation or recursion.
