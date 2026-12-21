/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalHighLow546

/-! A quadratic consequence of the high/low terminal coverage bound. -/

namespace ClassicalSchur.TerminalHighLowQuadratic546

open Finset MixedPairCore TerminalSaturation546 TerminalClosure546 TerminalHighLow546

set_option maxRecDepth 4096 in
theorem terminal_quadratic {c : Word} (hp : Proper 546 c) (hs : Saturated c) :
    let B := terminal c
    let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
    let L := B.filter (· ≤ 135)
    ((L.card : ℤ) - (H.card : ℤ))^2 + (L.card : ℤ) + (H.card : ℤ) ≤
      (B.card : ℤ)^2 + (B.card : ℤ) - 546 := by
  let B := terminal c
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun x => 274 ≤ x ∧ x ≤ 545)
  let L := C.filter (· ≤ 135)
  have hL : L = B.filter (· ≤ 135) := by
    ext x
    simp only [L,C,mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, hl⟩
      exact ⟨hx, hl⟩
    · rintro ⟨hx, hl⟩
      exact ⟨⟨hx, by omega⟩, hl⟩
  have hH : H.card ≤ 272 := by
    have hsub : H ⊆ Icc 274 545 := fun _ h => mem_Icc.mpr (mem_filter.mp h).2
    have hh := card_le_card hsub
    have he : (Icc 274 545).card = 272 := by decide
    omega
  have hbound := terminal_bound hp hs
  change (272-H.card) + Nat.choose (L.card+1) 2 ≤
    C.card + H.card*C.card + H.card*L.card + Nat.choose (C.card+1) 2 at hbound
  have hbNat : 272 + Nat.choose (L.card+1) 2 ≤ H.card +
      C.card + H.card*C.card + H.card*L.card + Nat.choose (C.card+1) 2 := by omega
  have hb : (272 : ℤ) + (Nat.choose (L.card+1) 2 : ℤ) ≤ (H.card : ℤ) +
      (C.card : ℤ) + (H.card : ℤ)*(C.card : ℤ) +
      (H.card : ℤ)*(L.card : ℤ) + (Nat.choose (C.card+1) 2 : ℤ) := by
    exact_mod_cast hbNat
  have hmNat := Nat.two_mul_choose_two (C.card+1)
  have hlNat := Nat.two_mul_choose_two (L.card+1)
  simp only [Nat.add_sub_cancel] at hmNat hlNat
  have hm : (2 : ℤ)*(Nat.choose (C.card+1) 2 : ℤ) = (C.card : ℤ)*((C.card : ℤ)+1) := by
    have h : (2 : ℤ)*(Nat.choose (C.card+1) 2 : ℤ) = ((C.card : ℤ)+1)*(C.card : ℤ) := by
      exact_mod_cast hmNat
    simpa [mul_comm] using h
  have hl : (2 : ℤ)*(Nat.choose (L.card+1) 2 : ℤ) = (L.card : ℤ)*((L.card : ℤ)+1) := by
    have h : (2 : ℤ)*(Nat.choose (L.card+1) 2 : ℤ) = ((L.card : ℤ)+1)*(L.card : ℤ) := by
      exact_mod_cast hlNat
    simpa [mul_comm] using h
  have hpNat := terminal_card_partition hp
  change B.card = 1 + C.card + H.card at hpNat
  have hpart : (B.card : ℤ) = 1 + (C.card : ℤ) + (H.card : ℤ) := by
    exact_mod_cast hpNat
  change (((B.filter (· ≤ 135)).card : ℤ) - (H.card : ℤ))^2 +
    ((B.filter (· ≤ 135)).card : ℤ) + (H.card : ℤ) ≤
      (B.card : ℤ)^2 + (B.card : ℤ) - 546
  rw [← hL]
  nlinarith

end ClassicalSchur.TerminalHighLowQuadratic546
