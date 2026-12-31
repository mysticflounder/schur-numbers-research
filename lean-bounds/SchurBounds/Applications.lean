/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import SchurBounds.Catalog
import ClassicalSchur.IntervalExtension
import ClassicalSchur.Rule90Signed

/-!
# Bounds used by the six-colour obstruction arguments

The ten-run argument uses the first four Schur bounds. The signed-row and
cap arguments use a four-colour sum in a particular order of equalities.
The interval extension argument uses a triangle on five-coloured edges.
-/

namespace ClassicalSchur

theorem small_schur_upper_bounds :
    schurNumber 1 ≤ 1 ∧ schurNumber 2 ≤ 4 ∧ schurNumber 3 ≤ 13 ∧ schurNumber 4 ≤ 44 :=
  ⟨schurNumber_le_of_not_coveredBySumFree_Icc
      (not_coveredBySumFree_Icc_sub_one_of_triangleRamsey (triangleRamsey_ramseyBound 1)),
    schurNumber_le_of_not_coveredBySumFree_Icc
      (not_coveredBySumFree_Icc_sub_one_of_triangleRamsey (triangleRamsey_ramseyBound 2)),
    schurNumber_le_of_not_coveredBySumFree_Icc not_coveredBySumFree_Icc_fourteen_three,
    schurNumber_four_compact.le⟩

theorem Rule90.noFour45 : Rule90.NoFour45 := by
  intro f
  obtain ⟨x, y, hx, hy, hxy, h₁, h₂⟩ := SchurBounds.schur_4_upper_44 f
  exact ⟨x, y, hx, hy, hxy, h₁, h₁.symm.trans h₂.symm⟩

theorem Rule90.signedRow_pair_le_95 {c : ℕ → Fin 5} (hc : Rule90.Proper Rule90.D c)
    (a b : Fin 5) (hab : a ≠ b) :
    (Rule90.signedRow.filter fun x => c x = a ∨ c x = b).card ≤ 95 :=
  Rule90.signedRow_pair_le Rule90.noFour45 hc a b hab

private theorem no_mono_chain {N : ℕ} {c : ℕ → Fin 6} (hc : SchurColoring N c) :
    ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ N → ¬ (c x = c y ∧ c y = c (x + y)) := by
  rintro x y hx hy hxy ⟨h₁, h₂⟩
  exact hc x y hx hy hxy h₁ (h₁.trans h₂).symm

namespace CapInteraction

theorem not_both_shapes_of_proper {c : ℕ → Fin 6} {i j : Fin 6} (hc : SchurColoring 548 c)
    (h546 : HasShape c 546 i R546 ∨ HasShape c 546 i I546)
    (h548 : HasShape c 548 j R548 ∨ HasShape c 548 j I548) : False :=
  not_both_shapes (no_mono_chain hc) Rule90.noFour45 h546 h548

end CapInteraction

namespace IntervalExtension

open CapInteraction

theorem ramseyFive307 : RamseyFive307 := by
  intro c
  obtain ⟨x, y, z, hxy, hyz, hxz, hy⟩ := SchurBounds.ramsey_5_upper_307 c
  exact ⟨x, y, z, hxy, hyz, hy, hy.symm.trans hxz⟩

theorem no_interval546_of_proper742 {c : ℕ → Fin 6} {q : Fin 6}
    (hc : SchurColoring 742 c) : ¬ HasShape c 546 q I546 :=
  fun hs => not_extend_742 hs (no_mono_chain hc) ramseyFive307

theorem no_interval548_of_proper744 {c : ℕ → Fin 6} {q : Fin 6}
    (hc : SchurColoring 744 c) : ¬ HasShape c 548 q I548 :=
  fun hs => not_extend_744 hs (no_mono_chain hc) ramseyFive307

end IntervalExtension

end ClassicalSchur
