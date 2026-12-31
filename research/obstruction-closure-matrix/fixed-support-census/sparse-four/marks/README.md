# Three periodic mark certificates

21 December 2026

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160.**
Three of the 76 rows with eight splits in the [four-site cover](../README.md)
are excluded. This leaves 73 rows on 66 distinct supports in that part
of the cover. The [Ramsey proof](../../../../../lean-bounds/SchurBounds/TriangleRamseyFour62.lean)
supplies R₅(3) ≤ 307 for the argument below.

| A | D | g | Mark residues |
| --- | --- | ---: | --- |
| 52, 130, 234, 299 | 78, 117, 182, 260 | 13 | 0,1,2,3,8,9,10,11 modulo 14 |
| 78, 104, 247, 260 | 26, 39, 52, 182 | 13 | 0,2,4,6 modulo 7 |
| 104, 234, 260, 416 | 26, 52, 182, 208 | 26 | 0,1,5,6 modulo 7 |

**PROVEN by direct argument.** Take all
marks i in [0,546/g) in the stated residue classes. The vertices
r + gi with 0 ≤ r < g give 312 distinct residues modulo 546. Each
split label is divisible by g. All edges between different copies r
have matched differences, so colour them by the common colour at
either sign of their difference. Within each copy, colour the edge
from i to j with i < j by the colour at g(j−i), using the opposite
site if the positive gap has the terminal colour L. This uses the
same nonterminal colour in every copy of an internal edge.

The five-colour Ramsey bound forces a monochromatic triangle. Any
triangle spanning copies has at least two matched differences. The
[two matched occurrences argument](../README.md#joint-pullbacks)
rules it out. Consequently some triple of marks inside a copy must
have its three gap sources all equal in colour. See also the earlier
translated triangle argument.

**EMPIRICALLY VERIFIED, conditional on both bounds.** For each row
[check.cpp](check.cpp) reads the complete mark set and constructs
all triples. Eleven source sets survive the elementary sum and
opposite-endpoint tests. Adjoining this one list of eleven options to
the NoFive pullback lists gives no compatible choices in any of the
three cases. The [receipt](receipt.out) records 13, 14 and 16 visits.
The checker requires all three rows to occur in the original cover.

Run in this directory on Trixie with the parent files available.

```sh
nice -n 19 g++ -O3 -std=c++20 -D_GLIBCXX_ASSERTIONS -Wall -Wextra check.cpp -o verify-marks
nice -n 19 ./verify-marks < ../full.txt > checked
cmp checked receipt.out
```
