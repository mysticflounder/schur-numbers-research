/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import SchurBounds.Higher
import SchurBounds.SchurFourCompact

/-!
# Upper bounds in the form used by Leaps in Bounds

The statements below expand the catalog's definitions into natural numbers and
finite types. The Schur test includes equal summands. For triangle Ramsey numbers
only the upper triangle of the edge-colouring function is used.
-/

namespace ClassicalSchur

/-- A triangle Ramsey bound on finite sets of natural numbers gives the same bound
for colorings on `Fin n`, in the form used by Leaps in Bounds. -/
theorem TriangleRamsey.toFin {k n : ℕ} (h : TriangleRamsey k n) :
    ∀ c : Fin n → Fin n → Fin k,
      ∃ a b d : Fin n, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d := by
  intro c
  let extend : ℕ → ℕ → ℕ := fun x y =>
    if hx : x < n then
      if hy : y < n then (c ⟨x, hx⟩ ⟨y, hy⟩).val else 0
    else 0
  have hedge (x : ℕ) (hx : x ∈ Finset.range n)
      (y : ℕ) (hy : y ∈ Finset.range n) (_ : x < y) :
      extend x y ∈ Finset.range k := by
    have hx := Finset.mem_range.mp hx
    have hy := Finset.mem_range.mp hy
    simp [extend, hx, hy]
  obtain ⟨a, ha, b, hb, d, hd, hab, hbd, hbc, hac⟩ :=
    h (Finset.range n) (Finset.range k) extend (by simp) (by simp) hedge
  have ha := Finset.mem_range.mp ha
  have hb := Finset.mem_range.mp hb
  have hd := Finset.mem_range.mp hd
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩, hab, hbd,
    Fin.ext (by simpa [extend, ha, hb, hd] using hac),
    Fin.ext (by simpa [extend, ha, hb, hd] using hbc)⟩

/-- A numerical upper bound forces a monochromatic sum on the next interval. -/
theorem monoSum_of_schurNumber_le {k n : ℕ} (h : schurNumber k ≤ n) :
    ∀ c : ℕ → Fin k, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ n + 1 ∧
      c x = c y ∧ c (x + y) = c x := by
  intro c
  by_contra hfree
  have hc : SchurColoring (n + 1) c := by
    intro x y hx hy hxy hsame hsum
    exact hfree ⟨x, y, hx, hy, hxy, hsame, hsum⟩
  have hle : n + 1 ≤ schurNumber k := le_csSup (bddAbove_schurColoring k) ⟨c, hc⟩
  exact (Nat.not_succ_le_self n) (hle.trans h)

end ClassicalSchur

open ClassicalSchur

namespace SchurBounds

theorem schur_4_lower_44 :
    ∃ c : ℕ → Fin 4, ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 44 ∧
      c x = c y ∧ c (x + y) = c x := by
  refine ⟨schurColouring44, ?_⟩
  rintro ⟨x, y, hx, hy, hxy, h₁, h₂⟩
  exact schurColoring_schurColouring44 x y hx hy hxy h₁ h₂

theorem schur_4_upper_44 :
    ∀ c : ℕ → Fin 4, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 44 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_four_compact.le

theorem schur_5_upper_301 :
    ∀ c : ℕ → Fin 5, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 301 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_five_le_301

theorem schur_6_upper_1836 :
    ∀ c : ℕ → Fin 6, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 1836 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_six_le_1836

theorem schur_7_upper_12853 :
    ∀ c : ℕ → Fin 7, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 12853 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_seven_le_12853

theorem schur_8_upper_102880 :
    ∀ c : ℕ → Fin 8, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 102880 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_eight_le_102880

theorem schur_9_upper_925921 :
    ∀ c : ℕ → Fin 9, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 925921 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_nine_le_925921

theorem schur_10_upper_9259300 :
    ∀ c : ℕ → Fin 10, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 9259300 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_ten_le_9259300

theorem schur_11_upper_101852301 :
    ∀ c : ℕ → Fin 11, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 101852301 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_eleven_le_101852301

theorem schur_12_upper_1222227744 :
    ∀ c : ℕ → Fin 12, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 1222227744 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_twelve_le_1222227744

theorem schur_13_upper_15888960673 :
    ∀ c : ℕ → Fin 13, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 15888960673 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_thirteen_le_15888960673

theorem schur_14_upper_222445449604 :
    ∀ c : ℕ → Fin 14, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ 222445449604 + 1 ∧
      c x = c y ∧ c (x + y) = c x :=
  monoSum_of_schurNumber_le schurNumber_fourteen_le_222445449604

theorem ramsey_4_upper_62 :
    ∀ c : Fin 62 → Fin 62 → Fin 4,
      ∃ a b d : Fin 62, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d :=
  TriangleRamsey.toFin triangleRamsey_four_62

theorem ramsey_5_upper_307 :
    ∀ c : Fin 307 → Fin 307 → Fin 5,
      ∃ a b d : Fin 307, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d :=
  TriangleRamsey.toFin triangleRamsey_five_307

theorem ramsey_6_upper_1838 :
    ∀ c : Fin 1838 → Fin 1838 → Fin 6,
      ∃ a b d : Fin 1838, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d :=
  TriangleRamsey.toFin triangleRamsey_six_1838

theorem ramsey_7_upper_12861 :
    ∀ c : Fin 12861 → Fin 12861 → Fin 7,
      ∃ a b d : Fin 12861, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d :=
  TriangleRamsey.toFin triangleRamsey_seven_12861

theorem ramsey_8_upper_102882 :
    ∀ c : Fin 102882 → Fin 102882 → Fin 8,
      ∃ a b d : Fin 102882, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d :=
  TriangleRamsey.toFin triangleRamsey_eight_102882

theorem ramsey_9_upper_925931 :
    ∀ c : Fin 925931 → Fin 925931 → Fin 9,
      ∃ a b d : Fin 925931, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d :=
  TriangleRamsey.toFin triangleRamsey_nine_925931

end SchurBounds
