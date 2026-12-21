# A coverage-count subcase with high site 544

20 December 2026. This note concerns terminal sets rather than full
six-colourings. `Large` remains open.

**PROVEN.** A saturated sum-free set
B ⊆ {1, …, 546} containing 546 and 544, with exactly 26 sites and no other
member in [274,545], has at most 10 members in [1,136].

The count is as follows. Since 545 is outside B, saturation
forces 1 ∈ B: the only possible blockers are 544+1=545 or 1+545=546.
Sum-freeness then excludes 2. The remaining 24 members C lie in [1,272]
because 273+273=546. There are 271 targets in [274,545] other than 544.

Differences between C and the two high members contribute at most 48
targets. Sums from C contribute at most 300−L(L+1)/2−(24−L) targets, where
L=|C ∩ [1,136]|, since the L(L+1)/2 sums of two such low members are
at most 272, and each of the 24−L pairs {1,y} with y in C outside [1,136]
also sums to at most 273. These two families of unordered pairs are disjoint.
A sum using 544 and a member of C can only be 545=544+1,
already counted among differences as 546−1; sums using 546 lie outside
the target range. No target can be half a member of B, and differences
within C or between 544 and 546 lie below the target range. Thus coverage
would require 271 ≤ 48+300−L(L+1)/2−(24−L), which fails for L ≥ 11.

The argument was independently reviewed and formalized as
[`TerminalOneHigh546.word_exclusion`](../../lean/ClassicalSchur/TerminalOneHigh546.lean).

## Complete terminal-set classification at high site 544

**EMPIRICALLY VERIFIED.** The independently audited SAT encoding and
checked LRAT certificate in [high544-certificate](high544-certificate/README.md)
exclude every saturated sum-free B containing 546, with 544 as its only
other member in [274,545], and with |B| ≤ 137. The explicit
[138-site witness](high-site-sharpness.md) is accepted by the same
terminal-set conditions. This finite check is not a Lean proof.

**EMPIRICALLY VERIFIED, conditional on the certificate and its encoding.**
Every such B is exactly {1, 3, …, 271} ∪ {544, 546}. Indeed, saturation
forces 1 ∈ B as above. Sum-freeness excludes 272 because 272+272=544,
and 273 because 273+273=546; it also forbids consecutive members since
1 belongs to B. The other members therefore form a nonconsecutive subset
of [1,271], which has at most 136 members. Equality forces the unique
maximum independent set {1,3,…,271}. The checked lower bound |B| ≥ 138
forces equality, and the explicit witness attains it.

**EMPIRICALLY VERIFIED, conditional on `NoFive` and the certificate and its
encoding.** No proper six-colouring through 546 has a saturated terminal
class whose only member in [274,545] is 544. The classification above has
no even terminal site at most 322, whereas the Lean theorem
[`terminal_even_le_322`](../../lean/ClassicalSchur/TerminalMultiples546.lean)
requires one under the open `NoFive` input. This excludes the 544 subcase
under those premises; it does not close `Large`.

**PROVEN in Lean, conditional on `NoFive` and the explicit cardinality
premise |B| ≥ 138.** The theorem
[`Terminal544Classification.excluded_of_card_ge_138`](../../lean/ClassicalSchur/Terminal544Classification.lean)
formalizes the elementary part of this exclusion. It takes the cardinality
bound as a hypothesis; it does not import or check the SAT certificate.
