/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.CapInteraction
import ClassicalSchur.MixedPairCore
import ClassicalSchur.SchurBound

/-! Unconditional five-colour palette restrictions on scaled prefixes. -/

namespace ClassicalSchur.TerminalFourPalette546
open MixedPairCore

theorem no_four_65 (f : Nat → Fin 4) : ¬ Proper 65 f := by
  intro h
  have hR : TriangleRamsey 4 66 := by
    simpa [ramseyBound_four] using triangleRamsey_ramseyBound 4
  have hnot := not_coveredBySumFree_Icc_sub_one_of_triangleRamsey hR
  apply hnot
  refine ⟨fun i => {x | 1 ≤ x ∧ x ≤ 65 ∧ f x = i}, ?_, ?_⟩
  · intro i x hx y hy hz
    exact h x y hx.1 hy.1 hz.2.1 ⟨hx.2.2.trans hy.2.2.symm, hy.2.2.trans hz.2.2.symm⟩
  · intro x hx
    simp only [Set.mem_Icc] at hx
    simp only [Set.mem_iUnion]
    exact ⟨f x, hx.1, hx.2, rfl⟩

theorem scaled_pair_occurs {c : Nat → Fin 6} (hc : Proper 546 c)
    {d : Nat} (hd : 0 < d) (hb : 65 * d ≤ 546)
    {i j : Fin 6} (hij : i ≠ j) :
    ∃ x, 1 ≤ x ∧ x ≤ 65 ∧ (c (x*d) = i ∨ c (x*d) = j) := by
  classical
  by_contra hn
  have avoid (x : Nat) (hx : 1 ≤ x) (hx' : x ≤ 65) :
      c (x*d) ≠ i ∧ c (x*d) ≠ j := by
    constructor <;> intro he <;> apply hn <;> exact ⟨x,hx,hx',by simp [he]⟩
  let f : Nat → Fin 4 := fun x => CapInteraction.encode i j (c (x*d))
  apply no_four_65 f
  intro a b ha hb' hab hmono
  have aa := avoid a ha (by omega)
  have bb := avoid b hb' (by omega)
  have ab := avoid (a+b) (by omega) hab
  have h1 := CapInteraction.encode_injective hij aa.1 aa.2 bb.1 bb.2 hmono.1
  have h2 := CapInteraction.encode_injective hij bb.1 bb.2 ab.1 ab.2 hmono.2
  apply hc (a*d) (b*d) (Nat.mul_pos ha hd) (Nat.mul_pos hb' hd) (by nlinarith)
  exact ⟨h1, by simpa [Nat.add_mul] using h2⟩

theorem all_other_colours_of_absent {c : Nat → Fin 6} (hc : Proper 546 c)
    {d : Nat} (hd : 0 < d) (hb : 65*d ≤ 546)
    (habs : ∀ x, 1 ≤ x → x ≤ 65 → c (x*d) ≠ c 546)
    {j : Fin 6} (hj : j ≠ c 546) :
    ∃ x, 1 ≤ x ∧ x ≤ 65 ∧ c (x*d) = j := by
  obtain ⟨x,hx,hx',he | he⟩ := scaled_pair_occurs hc hd hb hj
  · exact ⟨x,hx,hx',he⟩
  · exact (habs x hx hx' he).elim

end ClassicalSchur.TerminalFourPalette546
