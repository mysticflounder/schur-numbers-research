/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Cut15.P000
import ClassicalSchur.Upper26Cut15.P001
import ClassicalSchur.Upper26Cut15.P002
import ClassicalSchur.Upper26Cut15.P003
import ClassicalSchur.Upper26Cut15.P004
import ClassicalSchur.Upper26Cut15.P005
import ClassicalSchur.Upper26Cut15.P006
import ClassicalSchur.Upper26Cut15.P007
import ClassicalSchur.Upper26Cut15.P008
import ClassicalSchur.Upper26Cut15.P009
import ClassicalSchur.Upper26Cut15.P010
import ClassicalSchur.Upper26Cut15.P011
import ClassicalSchur.Upper26Cut15.P012
import ClassicalSchur.Upper26Cut15.P013
import ClassicalSchur.Upper26Cut15.P014
import ClassicalSchur.Upper26Cut15.P015

namespace Upper26CutShard.G00
open ClassicalSchur.Upper26Cuts

def profiles : List ((Fin 10 → ℤ) × (Fin 15 → ℤ)) :=
  [(Upper26CutShard.P000.low, Upper26CutShard.P000.high),
    (Upper26CutShard.P001.low, Upper26CutShard.P001.high),
    (Upper26CutShard.P002.low, Upper26CutShard.P002.high),
    (Upper26CutShard.P003.low, Upper26CutShard.P003.high),
    (Upper26CutShard.P004.low, Upper26CutShard.P004.high),
    (Upper26CutShard.P005.low, Upper26CutShard.P005.high),
    (Upper26CutShard.P006.low, Upper26CutShard.P006.high),
    (Upper26CutShard.P007.low, Upper26CutShard.P007.high),
    (Upper26CutShard.P008.low, Upper26CutShard.P008.high),
    (Upper26CutShard.P009.low, Upper26CutShard.P009.high),
    (Upper26CutShard.P010.low, Upper26CutShard.P010.high),
    (Upper26CutShard.P011.low, Upper26CutShard.P011.high),
    (Upper26CutShard.P012.low, Upper26CutShard.P012.high),
    (Upper26CutShard.P013.low, Upper26CutShard.P013.high),
    (Upper26CutShard.P014.low, Upper26CutShard.P014.high),
    (Upper26CutShard.P015.low, Upper26CutShard.P015.high)]

def expected : Coeff 10 15 := fun k => match k with
  | none => 729591
  | some (.inl i) => (#[-29, -7, -31, -52, -73, -92, -105, -122, -151, -143] : Array ℤ)[i.val]!
  | some (.inr i) => (#[224, 192, 165, 136, 108, 88, 72, 51, 23, 14, 8, 7, 14, -5, -32] : Array ℤ)[i.val]!

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficients : profileListCoeffs profiles = expected := by
  simp only [profileListCoeffs, profiles, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil,
    Upper26CutShard.P000.coefficient,
    Upper26CutShard.P001.coefficient,
    Upper26CutShard.P002.coefficient,
    Upper26CutShard.P003.coefficient,
    Upper26CutShard.P004.coefficient,
    Upper26CutShard.P005.coefficient,
    Upper26CutShard.P006.coefficient,
    Upper26CutShard.P007.coefficient,
    Upper26CutShard.P008.coefficient,
    Upper26CutShard.P009.coefficient,
    Upper26CutShard.P010.coefficient,
    Upper26CutShard.P011.coefficient,
    Upper26CutShard.P012.coefficient,
    Upper26CutShard.P013.coefficient,
    Upper26CutShard.P014.coefficient,
    Upper26CutShard.P015.coefficient]
  decide +kernel

end Upper26CutShard.G00
