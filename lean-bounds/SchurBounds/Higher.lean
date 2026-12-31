/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import SchurBounds.TriangleRamseyFour62

/-!
# Numerical upper bounds for seven through fourteen colours

Starting with the four-colour theorem of Fettes, Kramer and Radziszowski,
the triangle Ramsey recurrence gives upper bounds `rₖ` for `R_k(3)`.
For even `k` we use `S(k) ≤ rₖ - 2`. For odd `k` the centred interval
argument at the preceding even bound saves `k - 1` over `rₖ - 2`.
-/

namespace ClassicalSchur

theorem triangleRamsey_seven_12861 : TriangleRamsey 7 12861 :=
  triangleRamsey_succ triangleRamsey_six_1838

theorem triangleRamsey_eight_102882 : TriangleRamsey 8 102882 :=
  triangleRamsey_succ triangleRamsey_seven_12861

theorem triangleRamsey_nine_925931 : TriangleRamsey 9 925931 :=
  triangleRamsey_succ triangleRamsey_eight_102882

theorem triangleRamsey_ten_9259302 : TriangleRamsey 10 9259302 :=
  triangleRamsey_succ triangleRamsey_nine_925931

theorem triangleRamsey_eleven_101852313 : TriangleRamsey 11 101852313 :=
  triangleRamsey_succ triangleRamsey_ten_9259302

theorem triangleRamsey_twelve_1222227746 : TriangleRamsey 12 1222227746 :=
  triangleRamsey_succ triangleRamsey_eleven_101852313

theorem triangleRamsey_thirteen_15888960687 : TriangleRamsey 13 15888960687 :=
  triangleRamsey_succ triangleRamsey_twelve_1222227746

theorem triangleRamsey_fourteen_222445449606 : TriangleRamsey 14 222445449606 :=
  triangleRamsey_succ triangleRamsey_thirteen_15888960687

theorem schurNumber_seven_le_12853 : schurNumber 7 ≤ 12853 :=
  schurNumber_le_of_not_coveredBySumFree_Icc
    (not_coveredBySumFree_Icc_of_triangleRamsey triangleRamsey_six_1838)

theorem schurNumber_eight_le_102880 : schurNumber 8 ≤ 102880 :=
  schurNumber_le_of_not_coveredBySumFree_Icc
    (not_coveredBySumFree_Icc_sub_one_of_triangleRamsey triangleRamsey_eight_102882)

theorem schurNumber_nine_le_925921 : schurNumber 9 ≤ 925921 :=
  schurNumber_le_of_not_coveredBySumFree_Icc
    (not_coveredBySumFree_Icc_of_triangleRamsey triangleRamsey_eight_102882)

theorem schurNumber_ten_le_9259300 : schurNumber 10 ≤ 9259300 :=
  schurNumber_le_of_not_coveredBySumFree_Icc
    (not_coveredBySumFree_Icc_sub_one_of_triangleRamsey triangleRamsey_ten_9259302)

theorem schurNumber_eleven_le_101852301 : schurNumber 11 ≤ 101852301 :=
  schurNumber_le_of_not_coveredBySumFree_Icc
    (not_coveredBySumFree_Icc_of_triangleRamsey triangleRamsey_ten_9259302)

theorem schurNumber_twelve_le_1222227744 : schurNumber 12 ≤ 1222227744 :=
  schurNumber_le_of_not_coveredBySumFree_Icc
    (not_coveredBySumFree_Icc_sub_one_of_triangleRamsey triangleRamsey_twelve_1222227746)

theorem schurNumber_thirteen_le_15888960673 : schurNumber 13 ≤ 15888960673 :=
  schurNumber_le_of_not_coveredBySumFree_Icc
    (not_coveredBySumFree_Icc_of_triangleRamsey triangleRamsey_twelve_1222227746)

theorem schurNumber_fourteen_le_222445449604 : schurNumber 14 ≤ 222445449604 :=
  schurNumber_le_of_not_coveredBySumFree_Icc
    (not_coveredBySumFree_Icc_sub_one_of_triangleRamsey triangleRamsey_fourteen_222445449606)

end ClassicalSchur
