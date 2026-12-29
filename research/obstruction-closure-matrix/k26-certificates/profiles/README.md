# A list of 1,098 possible profiles at size 26

**PROVEN in Lean.** Let B be an inclusion-maximal sum-free subset of [1,546]
(doubles count as sums) with 546 ∈ B and |B| = 26. Then the parity profile
(q,r,s) of B, as defined by `TerminalK26Coverage.Profile`, is on a fixed list of
1,098 triples. The same holds for the terminal class of every saturated proper
six-colouring of [1,546] whose terminal class has 26 members.

| Statement | Lean |
|---|---|
| Maximal sets | [`Capacity26.maximal1098`](../../../../lean/ClassicalSchur/TerminalK26Profiles.lean) |
| Saturated words | [`Capacity26.saturated1098`](../../../../lean/ClassicalSchur/TerminalK26Profiles.lean) |
| No maximal set of this kind has exactly 19 odd members | [`OddAudit.maximal_excludes_19_split`](../../../../lean/ClassicalSchur/TerminalK26Profiles/ClassicalCase.lean) |

The list bounds what remains. It does not say that any of the profiles occurs,
and it does not prove S(6) = 545.

## Counting the reasons why a site cannot be inserted

Put A = B ∖ {546}. Low sites are 1–272 and high sites are 274–545; 273 is not in B,
since 273 + 273 = 546. Let q be the number of high members of A, r and s the numbers of
low and high odd members, a = 25−q−r and b = q−s the numbers of low and high even
members, o = r+s and e = a+b. Let i and j count the odd and the even members up to 135,
and put T(n) = n(n+1)/2.

By maximality every site is a member of A, a complement about 546, half of an even member,
a sum of two members (possibly equal) or a positive difference. There are 272 sites
of each parity apart from 273, and 136 high sites of each parity. This gives four bounds, for the same i and j:

    272 ≤ 2o + 2oe − sb + e
    272 ≤ 2e + o² + e² − T(s) − T(b) + e
    136 ≤ o + ra − ij + (r+i)b + (a+j)s
    136 ≤ e + T(r) + T(a) − T(i) − T(j) + (r+i)s + (a+j)b

With the bounds 1 ≤ q ≤ 14, these tests and the exclusion of 19 odd members leave 1,100
triples (`maximal1100`). The exclusions of (14,7,10) and (14,10,6) leave 1,098. The other eight
exclusions in the [parent table](../README.md) have 19 odd members and are already covered.

## Exactly 19 odd members

With 19 odd members the first bound holds with equality on the odd sites, so each odd site has exactly one
reason. Attach both signs and reduce modulo divisors of 273. This gives an identity between
multisets of residues with six unknown even entries. A weight on the residues refutes the
identity for given entries. The Lean proof checks one such witness for each of 18,564 sorted
inputs modulo 13, except 8, and for each of the 5,832 lifts of those 8 modulo 39.

[`generate.py`](generate.py) finds the witnesses and writes `Joins.lean`, `Lower.lean` and `Upper0.lean` to
`Upper7.lean` next to itself. The public files add the licence header and use module names
under `ClassicalSchur.TerminalK26Profiles`; their bodies are the same. The search is not trusted: the kernel checks every witness.

## Checking

    cd lean
    lake build ClassicalSchur.TerminalK26ProfilesAudit

The audit module prints the axioms of the theorems above: `propext`, `Classical.choice`
and `Quot.sound`.
