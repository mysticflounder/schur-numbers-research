#!/usr/bin/env bash
# From lean-bounds/ after the build, run
# lake env bash check-catalog.sh /path/to/leaps-in-bounds
set -euo pipefail
if [[ $# != 1 || ! -f SchurBounds.lean || -z "${LEAN_PATH:-}" ]]; then
  echo 'Run from lean-bounds/ with lake env bash check-catalog.sh /path/to/leaps-in-bounds' >&2
  exit 2
fi
formal=$(cd "$1/formal" && pwd)
out="$PWD/.lake/catalog-check"
mkdir -p "$out/LeapsInBounds/Statements"
export LEAN_PATH="$out:$LEAN_PATH"

# Compile just the two unmodified definitions against this package's Mathlib.
for subject in Schur MulticolorRamsey; do
  module="LeapsInBounds/Statements/$subject"
  lean -R "$formal" -o "$out/$module.olean" "$formal/$module.lean"
done

lean --stdin <<'LEAN'
import LeapsInBounds.Statements.Schur
import LeapsInBounds.Statements.MulticolorRamsey
import SchurBounds

example : LeapsInBounds.Schur.LowerBound 4 44 := SchurBounds.schur_4_lower_44
example : LeapsInBounds.Schur.UpperBound 4 44 := SchurBounds.schur_4_upper_44
example : LeapsInBounds.Schur.UpperBound 5 301 := SchurBounds.schur_5_upper_301
example : LeapsInBounds.Schur.UpperBound 6 1836 := SchurBounds.schur_6_upper_1836
example : LeapsInBounds.Schur.UpperBound 7 12853 := SchurBounds.schur_7_upper_12853
example : LeapsInBounds.Schur.UpperBound 8 102880 := SchurBounds.schur_8_upper_102880
example : LeapsInBounds.Schur.UpperBound 9 925921 := SchurBounds.schur_9_upper_925921
example : LeapsInBounds.Schur.UpperBound 10 9259300 := SchurBounds.schur_10_upper_9259300
example : LeapsInBounds.Schur.UpperBound 11 101852301 := SchurBounds.schur_11_upper_101852301
example : LeapsInBounds.Schur.UpperBound 12 1222227744 := SchurBounds.schur_12_upper_1222227744
example : LeapsInBounds.Schur.UpperBound 13 15888960673 := SchurBounds.schur_13_upper_15888960673
example : LeapsInBounds.Schur.UpperBound 14 222445449604 := SchurBounds.schur_14_upper_222445449604
example : LeapsInBounds.MulticolorRamsey.UpperBound 4 62 := SchurBounds.ramsey_4_upper_62
example : LeapsInBounds.MulticolorRamsey.UpperBound 5 307 := SchurBounds.ramsey_5_upper_307
example : LeapsInBounds.MulticolorRamsey.UpperBound 6 1838 := SchurBounds.ramsey_6_upper_1838
example : LeapsInBounds.MulticolorRamsey.UpperBound 7 12861 := SchurBounds.ramsey_7_upper_12861
example : LeapsInBounds.MulticolorRamsey.UpperBound 8 102882 := SchurBounds.ramsey_8_upper_102882
example : LeapsInBounds.MulticolorRamsey.UpperBound 9 925931 := SchurBounds.ramsey_9_upper_925931
LEAN
echo 'All 18 declarations check against the supplied Leaps in Bounds statements.'
