# A colour-class size cap from sum-free structure

**PROVEN in Lean, conditional on `NoFive`.**
In any proper six-colouring of [1,546], every colour class B has at most
219 sites, including the colour class of 546. Here `NoFive` is the assertion
that there is no proper five-colouring of [1,161]. This bound applies to the
original colouring; it requires neither saturation nor an ordering of the
colours. A further Lean theorem gives the sharper bound of 218 for every colour
other than the colour of 546. Neither bound closes `Large`.

## Argument

The sum-free structure theorem of Deshouillers, Freiman, Sós and Temkin is
stated as [Theorem 2.2 in Balogh, Liu, Sharifzadeh and Treglown](https://web.mat.bham.ac.uk/A.Treglown/sumfreeFINAL.pdf).
For a sum-free subset S of [1,n], at least one of the following holds:

1. |S| ≤ 2n/5 + 1;
2. every element of S is odd;
3. |S| ≤ min(S).

The source uses the usual sum-free condition, including repeated summands, as
does the Schur-colouring problem here.

Properness makes B sum-free. Under `NoFive`, every colour occurs among the
first 161 sites and among their doubles: if one colour were absent from either
set, restricting to it and rescaling when necessary would produce a proper
five-colouring of [1,161]. Thus B contains a site c ≤ 161 and an even site.
Apply the theorem with n=546 and S=B. The first alternative gives
|B| ≤ 219, since 2·546/5+1=219.4 and |B| is an integer. The second cannot hold
because B contains an even site. In the third, |B| ≤ min(B) ≤ c ≤ 161. Thus
all three alternatives give the asserted cap.

## Lean status

[`DFSTPort.dense_structure_546`](../../lean/ClassicalSchur/DFSTPort/TerminalBridge.lean)
proves the 546-site structure hypothesis, and `DFSTPort.colour_card_le_219`
combines it with the original bridge for every colour class of a proper word.
The same file includes `DFSTPort.terminal_card_le_219` for the terminal class.
These results were replayed and source-reviewed with only standard axioms.
The integrated `ClassicalSchur SchurProofLibrary` build passed. The cap still
assumes `NoFive`, an open Lean input, and does not prove `Large`.

`DFSTPort.colour_card_le_218_of_ne_terminal` strengthens the cap to 218 for
colour i under the explicit premise `i ≠ d 546`, in addition to properness and
`NoFive`. Its proof uses the sharper structure theorem with the colour class's
maximum at most 545. The theorem passed its targeted build, source review, and
standard-axiom audit and the integrated library build.

`DFSTPort.colour_size_max_bound` gives a size-dependent restriction under
properness and `NoFive`: for any colour class B with |B| ≥ 162,

    5|B| ≤ 2 max(B) + 4.

The size premise makes B nonempty, as required for its maximum. For example,
|B| ≥ 200 forces max(B) ≥ 498. The theorem passed a single-file Lean check,
source review, the integrated library build, and the standard-axiom audit.
`NoFive` remains an open input, and this restriction does not close `Large`.

The earlier [`TerminalDenseCap546.colour_card_le_219`](../../lean/ClassicalSchur/TerminalDenseCap546.lean)
bridge takes both `NoFive` and `DenseStructure546` as explicit inputs; the
`DFSTPort` theorem supplies the latter.
