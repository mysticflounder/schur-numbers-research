# Fixed-support terminal growth and census

These records concern an ordinary proper six-colouring through 546. A split
is a pair `{x, 546 − x}` with different colours, and the terminal colour is
the colour at 546. Terminal insertions retain all original terminal sites and
only remove sites from the other colour classes. Neither calculation settles
the existence of a colouring through 546 or closes `Large`.

* [Three-site census](sparse/README.md): **EMPIRICALLY VERIFIED, conditional
  on S(5) ≤ 160.** Fixed-support saturation reaches a representative with at
  least four terminal sites below 546. This is a conclusion about a
  representative, not necessarily the original colouring.
* [Four-site census](sparse-four/README.md): **EMPIRICALLY VERIFIED,
  conditional on S(5) ≤ 160.** The 1,075 retained rows pass necessary tests;
  they are not known colourings. Counts by split number are 597, 394, 76,
  and 8 for six through nine splits. Under the same premise, a word with at
  least ten splits has a fixed-support representative with at least five
  terminal sites below 546. The [three mark exclusions](sparse-four/marks/README.md)
  also use the [Lean bound R₅(3) ≤ 307](../../../lean-bounds/SchurBounds/TriangleRamseyFour62.lean).
* [Rotation growth](rotations/README.md): **EMPIRICALLY VERIFIED, conditional
  on the documented finite checks and their paper argument.** A word with at
  most six splits admits a terminal-only extension with at least 75 terminal
  sites including 546; its original terminal sites and split labels remain.
  The bound does not apply to the original terminal class. This calculation
  needs neither S(5) ≤ 160 nor the Ramsey premise.

The checked computations, inputs, receipts, and replay instructions are
included in each directory. The supporting [growth argument](growth.md)
explains high-site compatibility and preservation of the original support.
The rotation enumeration uses GNU libstdc++ extensions to `std::bitset`; its
recorded full replay was run with GNU C++ on Trixie. These calculations have
not been turned into Lean certificates. The four-site search keeps a row when
its work limit is reached; no limit was reached in the recorded complete run.
On macOS, use an installed GNU compiler such as `g++-16` for the rotation
programs; Apple clang's default library lacks the required bitset operations.
`shasum -a 256` can be used in place of `sha256sum`.

On 25 December 2026, the three-site and four-site full replays, the three
periodic-mark checks, and the complete rotation replay were repeated from
these public files. The rotation enumerators agreed on the recorded hash,
and the direct insertion checker reported zero failures. The integer table
in the growth note was also reproduced.
