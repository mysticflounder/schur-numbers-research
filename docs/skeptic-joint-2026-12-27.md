# Math Skeptic audit of the two-site Rule 90 results

- **Target** [Joint extension at 8 and 16](../research/rule90-546/joint.md)
- **Date** 2026-12-27
- **Verdict** CERTIFIED for the scoped claims below

## Claim ledger

| Claim | Supported label | Adversarial check |
| --- | --- | --- |
| At least 18 of 68 even-indexed sites avoid the two pinned colours | PROVEN by checked SAT | Reconstructed all clauses independently and replayed both proof formats. Scaling by d preserves every index sum. |
| 50 UNKNOWN complements contain the requisite dilation | EMPIRICALLY VERIFIED | Two counts over all four possible steps give 37 at step four and 13 at step two, with no overlap. |
| At most 83 of the 103 signed sites carry the pinned colours | PROVEN in Lean | Checked the signed sum or difference argument, disjoint blocks, and endpoint indexing. A separate dynamic program allows 83 under just the two distance constraints. |
| Joint extension criterion and all failure modes | PROVEN in Lean | Checked the double at 16, the repeated old summand at 4, and the mixed edge 8 + 16 = 24. All mixed triples contain both pins. |
| Availability examples and minimum renamed distance 101 | EMPIRICALLY VERIFIED | Recomputed sums on E and after each individual insertion. Tried all 120 permutations. The three-choice example has no choice at 16. |
| Second near-word, exact violations and distance at least 46 | PROVEN in Lean | Verified the digits, masks, packed numeral and padded input digest. Independently replayed 513 nodes with 17,140 packed triples. Both tree generators reproduced the sources byte for byte. |
| Distances at least 52 and 58 when both original pin colours change | PROVEN by finite witness checks | Independently solved the minimum vertex covers for all 20 insertion problems. Disjoint target classes permit addition. The minimizing target pairs for the deletion counts are (1,0) and (3,1). |
| Seven pair deletions | PROVEN in Lean | Matched all 15 masks to the three stored words. Rechecked each restricted colouring and both pins. All pairs avoid the original eight required sites. |
| Violation lists before pair deletion | EMPIRICALLY VERIFIED | Direct integer sums, including doubles. None of the three words is proper on E. |

## Certificate boundary

The [SAT generator](../research/rule90-546/pin_bound.py) produces 26,879
clauses with SHA-256
`a800466ed41bc97fe0f398877d25f14ad85447ed9daa9913ec857e017e93456b`.
The independent reconstruction iterated by sum on [1,136] and compared
clause multisets. It checked 11,960 small prefix decisions and a known
136-site colouring with 34 outside sites. The counter variables are
disjoint from the site variables. Renaming the three remaining colours
by first appearance on the even indices leaves every possible solution
represented. Repeated literals for doubles are removed.

The reproducible run reported UNSAT in CaDiCaL 3.1.0, VERIFIED in
drat-trim and VERIFIED UNSAT in cake_lpr. The checked bound concerns
a particular pair of colours. The same test with a limit of 18 outside
sites returned UNKNOWN. No optimality claim follows.

The staged public Lean library built successfully. The comparator audit
accepted the new declarations with the standard axiom allowance.
The SAT and insertion bounds are separate from the Lean library.
Five-colourability of D and both six-colour closure cases remain open.
