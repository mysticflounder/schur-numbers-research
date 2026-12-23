/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Midpoint
import Mathlib.Data.Nat.Dist

/-!
# Two pairs competing for one colour

A proper initial word forbids a monochromatic positive-summand equation.
The results below use only the relevant sites and positive differences.
No unrestricted Schur-number bound follows from these local assumptions.
-/

namespace ClassicalSchur.FourSiteObstruction

/-- Two distinct positive sites cannot both have the colour of their positive
    difference. -/
theorem different_sites_not_same_as_difference {k : Nat} {word : Nat → Fin k} {N x y : Nat}
    (proper : SchurColoring N word) (hx : 0 < x) (hy : 0 < y)
    (hxN : x ≤ N) (hyN : y ≤ N) (hne : x ≠ y) :
    ¬ (word x = word (Nat.dist x y) ∧ word y = word (Nat.dist x y)) := by
  intro ⟨hxd, hyd⟩
  rcases Nat.lt_or_gt_of_ne hne with hxy | hyx
  · have hd : Nat.dist x y = y - x := Nat.dist_eq_sub_of_le (Nat.le_of_lt hxy)
    have hp := proper x (y - x) hx (by omega) (by omega) (by simpa [hd] using hxd)
    have hs : x + (y - x) = y := by omega
    apply hp
    simpa [hs] using hyd.trans hxd.symm
  · have hd : Nat.dist x y = x - y := Nat.dist_eq_sub_of_le_right (Nat.le_of_lt hyx)
    have hp := proper y (x - y) hy (by omega) (by omega) (by simpa [hd] using hyd)
    have hs : y + (x - y) = x := by omega
    apply hp
    simpa [hs] using hxd.trans hyd.symm

/-- Two domain-restricted pairs whose cross differences carry their common
    colour cannot occur in a proper word. The private colours may coincide. -/
theorem no_two_competing_pairs {k : Nat} {word : Nat → Fin k} {N a b x y : Nat}
    {c d e : Fin k} (proper : SchurColoring N word)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (haN : a ≤ N) (hbN : b ≤ N) (hxN : x ≤ N) (hyN : y ≤ N)
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y)
    (a_domain : word a = c ∨ word a = d) (b_domain : word b = c ∨ word b = d)
    (x_domain : word x = c ∨ word x = e) (y_domain : word y = c ∨ word y = e)
    (hab_diff : word (Nat.dist a b) = d) (hxy_diff : word (Nat.dist x y) = e)
    (hax_diff : word (Nat.dist a x) = c) (hay_diff : word (Nat.dist a y) = c)
    (hbx_diff : word (Nat.dist b x) = c) (hby_diff : word (Nat.dist b y) = c) : False := by
  have hab_c : word a = c ∨ word b = c := by
    rcases a_domain with hac | had
    · exact Or.inl hac
    · rcases b_domain with hbc | hbd
      · exact Or.inr hbc
      · exact False.elim (different_sites_not_same_as_difference proper ha hb haN hbN hab
          ⟨had.trans hab_diff.symm, hbd.trans hab_diff.symm⟩)
  have hxy_c : word x = c ∨ word y = c := by
    rcases x_domain with hxc | hxe
    · exact Or.inl hxc
    · rcases y_domain with hyc | hye
      · exact Or.inr hyc
      · exact False.elim (different_sites_not_same_as_difference proper hx hy hxN hyN hxy
          ⟨hxe.trans hxy_diff.symm, hye.trans hxy_diff.symm⟩)
  rcases hab_c with hac | hbc <;> rcases hxy_c with hxc | hyc
  · exact different_sites_not_same_as_difference proper ha hx haN hxN hax
      ⟨hac.trans hax_diff.symm, hxc.trans hax_diff.symm⟩
  · exact different_sites_not_same_as_difference proper ha hy haN hyN hay
      ⟨hac.trans hay_diff.symm, hyc.trans hay_diff.symm⟩
  · exact different_sites_not_same_as_difference proper hb hx hbN hxN hbx
      ⟨hbc.trans hbx_diff.symm, hxc.trans hbx_diff.symm⟩
  · exact different_sites_not_same_as_difference proper hb hy hbN hyN hby
      ⟨hbc.trans hby_diff.symm, hyc.trans hby_diff.symm⟩


/-- The recorded four-site configuration obstructs an extension through 180.
    The hypotheses state the domain and difference facts of the witness;
    this theorem does not verify their derivation from its recorded prefix. -/
theorem recorded_configuration_no_extension {word : Nat → Fin 6}
    (proper : SchurColoring 180 word)
    (h165 : word 165 = 2 ∨ word 165 = 4)
    (h174 : word 174 = 2 ∨ word 174 = 4)
    (h179 : word 179 = 2 ∨ word 179 = 0)
    (h180 : word 180 = 2 ∨ word 180 = 0)
    (h9 : word 9 = 4) (h1 : word 1 = 0)
    (h14 : word 14 = 2) (h15 : word 15 = 2)
    (h5 : word 5 = 2) (h6 : word 6 = 2) : False := by
  apply no_two_competing_pairs (a := 165) (b := 174) (x := 179) (y := 180)
    (c := 2) (d := 4) (e := 0) proper <;> norm_num [Nat.dist] at * <;> assumption

end ClassicalSchur.FourSiteObstruction
