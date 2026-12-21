# A family of dense saturated terminal sets

**PROVEN.** For every integer a from 110 through 128, let

    Bₐ = [a, 2a−1] ∪ [4a−1, 546].

Each Bₐ contains 546 and is a saturated sum-free subset of [1,546]. These 19
sets have sizes 218, 215, …, 164. Each also meets the three scaled prefixes
{d, 2d, …, 161d} for d=1, 2, 3. These are necessary prefix hits for a terminal
class under `NoFive`; this family does not establish a six-colouring or close
`Large`.

Writing k=|Bₐ|, h=|Bₐ∩[274,545]|, m=|Bₐ∩[1,272]| and
ℓ=|Bₐ∩[1,135]|, direct counting gives

    k = 548−3a,    h = 547−4a,    m = a,    ℓ = 136−a.

## Proof

The sum of two low members lies in [2a,4a−2], between the two intervals.
The smallest sum of a low and high member is 5a−1 > 546, and the sum of two
high members is also greater than 546. Thus Bₐ is sum-free.

Every missing x<a is blocked by a and a+x, which are both in the low interval.
Every missing x in [2a,4a−2] is a sum of two members of [a,2a−1]. These are
all missing sites, so no site can be added while preserving sum-freeness.
The interval [a,161] lies in Bₐ and contains a multiple of each d=1, 2, 3,
which gives the stated prefix hits.

## The complement is not a colouring certificate

Split [1,546] ∖ Bₐ into five sets by residue modulo 5. Each has at most 110
sites, hence at most 161. Each also meets all three scaled prefixes: [1,15]
is in the complement, and for each residue modulo 5 and each d=1, 2, 3 it
contains a multiple of d in that residue class. These five sets are not
claimed to be sum-free. Their partition is only a witness that these numerical
size and prefix-hit conditions alone cannot exclude the family; it is not a
proper colouring of the complement. `Large` remains open.

**EMPIRICALLY VERIFIED, conditional on the encoding.** A
[fixed-prefix SAT certificate](prefix50-gap-certificate/README.md) excludes
all 19 sets when the first 50 sites follow one specified five-colour prefix.
It does not exclude them for arbitrary prefixes.
