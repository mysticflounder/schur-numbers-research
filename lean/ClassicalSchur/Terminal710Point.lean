/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Terminal710Fits

/-! A target selected by a mask witnesses a hit in every interval containing it. -/
namespace ClassicalSchur.Terminal710
private theorem price_eq' (p m x : Nat) :
    price p m x = if x % 2 = p then (m >>> x) % 2 else 0 := by
  change (bif Nat.beq (x%2) p then ((m >>> x)%2) else 0) = _
  split <;> rename_i h <;> simp [Nat.beq_eq, h]

private theorem price_le_hit {p m x l r : Nat} (hl : l ≤ x) (hr : x ≤ r) :
    price p m x ≤ hit m l r := by
  rw [price_eq']
  split
  · have hn := Nat.mod_lt (m >>> x) (by decide : 0 < 2)
    by_cases hx : (m >>> x) % 2 = 0
    · rw [hx]; exact Nat.zero_le _
    have he : (m >>> x) % 2 = 1 := by omega
    have hbit : (m >>> x).testBit 0 = true := by rw [Nat.testBit_zero, he]; rfl
    rw [Nat.testBit_shiftRight, Nat.add_zero] at hbit
    have hh : (m >>> l) % 2 ^ (r + 1 - l) ≠ 0 := by
      have hh' : ((m >>> l) % 2 ^ (r + 1 - l)).testBit (x - l) = true := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_sub_of_le hl, hbit,
            decide_eq_true (by omega : x - l < r + 1 - l)]
        rfl
      intro f; rw [f] at hh'; simp at hh'
    change (m >>> x) % 2 ≤ (bif Nat.beq ((m >>> l) % 2 ^ (r + 1 - l)) 0 then 0 else 1)
    have hb : Nat.beq ((m >>> l) % 2 ^ (r + 1 - l)) 0 = false := by
      apply Bool.eq_false_iff.mpr; exact fun h => hh (Nat.beq_eq.mp h)
    rw [he, hb]; exact le_rfl
  · exact Nat.zero_le _

private theorem price_zero {p m x : Nat} (hx : x % 2 ≠ p) : price p m x = 0 := by
  simp [price_eq', hx]

theorem sing_bound {c : Cell} {x : Nat} (hx : InCell c x) (hx546 : x ≤ 546) (p m : Nat) :
    price p m x + price p m (546 - x) + (if x % 2 = 0 then price p m (x / 2) else 0) ≤
      sing p m c := by
  rcases hx with ⟨ha,hb,hpar⟩
  apply Nat.add_le_add
  · change _ ≤ (bif Nat.beq (c.a % 2) p then _ else 0)
    by_cases h : c.a % 2 = p
    · rw [Nat.beq_eq.mpr h]
      exact Nat.add_le_add (price_le_hit ha hb)
        (price_le_hit (Nat.sub_le_sub_left hb 546) (Nat.sub_le_sub_left ha 546))
    · rw [price_zero (show x % 2 ≠ p by omega), price_zero (show (546-x)%2 ≠ p by omega)]
      exact Nat.zero_le _
  · split
    · rename_i he
      have h0 : Nat.beq (c.a % 2) 0 = true := Nat.beq_eq.mpr (by omega)
      change _ ≤ (bif Nat.beq (c.a % 2) 0 then _ else 0)
      rw [h0]
      exact price_le_hit (Nat.div_le_div_right ha) (Nat.div_le_div_right hb)
    · exact Nat.zero_le _

theorem plus_bound {c d : Cell} {x y : Nat} (hx : InCell c x) (hy : InCell d y) (p m : Nat) :
    price p m (x + y) ≤ plus p m c d := by
  rcases hx with ⟨ha,hb,hpar⟩
  rcases hy with ⟨hc,hd,hq⟩
  by_cases h : (c.a+d.a)%2 = p
  · unfold plus
    rw [show Nat.beq (Nat.mod (Nat.add c.a d.a) 2) p = true from Nat.beq_eq.mpr h]
    exact price_le_hit (Nat.add_le_add ha hc) (Nat.add_le_add hb hd)
  · rw [price_zero (show (x+y)%2 ≠ p by omega)]
    exact Nat.zero_le _

theorem gap_bound {c d : Cell} {x y : Nat} (hx : InCell c x) (hy : InCell d y) (p m : Nat) :
    price p m (Nat.dist x y) ≤ gap p m c d := by
  rcases hx with ⟨ha,hb,hpar⟩
  rcases hy with ⟨hc,hd,hq⟩
  by_cases h : (c.a+d.a)%2 = p
  · unfold gap
    rw [show Nat.beq (Nat.mod (Nat.add c.a d.a) 2) p = true from Nat.beq_eq.mpr h]
    exact price_le_hit (l := max (c.a-d.b) (d.a-c.b)) (r := max (c.b-d.a) (d.b-c.a))
      (by unfold Nat.dist; omega) (by unfold Nat.dist; omega)
  · rw [price_zero (show Nat.dist x y % 2 ≠ p by unfold Nat.dist; omega)]
    exact Nat.zero_le _
end ClassicalSchur.Terminal710
