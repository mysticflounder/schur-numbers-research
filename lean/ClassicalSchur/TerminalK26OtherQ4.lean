/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalNo710

/-! Exclusion of the size 26 terminal profile with 4 high sites, 15 odd low sites, and 4 odd high sites. -/
namespace ClassicalSchur.TerminalK26OtherQ4
open Finset ClassicalSchur.Terminal710 ClassicalSchur.TerminalSaturation546
open ClassicalSchur.TerminalTokens546

def root1 : List Cell := [⟨1,271,15⟩,⟨2,272,6⟩,⟨275,545,4⟩]
def Profile4 (B : Finset ℕ) : Prop :=
  let A := B.erase 546
  (A.filter fun x => x < 273 ∧ x % 2 = 1).card = 15 ∧
  (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 6 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 1).card = 4 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 0).card = 0

def db1 : Nat := 0x5555555555555555555555555555555555400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000044aaaaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d555555555555555540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c00000000000000000000000000000000000000000000000000155555555555555555555555555555555540000000000000000000000000000000000000000000000000001100000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000ccaaaaaaaaaaaaaaaaa8000000000000000000000000000000000aaaaaaaaaaaaaaaaa2aaaaaaaaaaaaaaaa800000000000000000000000000000000000000000000000000067d5555555555555555555555555555555555555555555555555555555555555555555155555555555555554000000000000000000000000000000000000000000000000000556aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000003ba0000000000000000000000000000000001555555555555555555555555555555555455555555555555555555555555555555555555555555555555500000000000000000155aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044d5555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555540000000000000000000000000000000000666aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000000000000000000000000000000000000000000000000000000000000002235555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555221
theorem checked1 : checkRows db1 1024 = true := by
  decide +kernel
theorem shard1 : shard db1 250 0xb821084210842108421084210842308c2308c2308c0008421084210842108c2308c2308c2308c2308c230002008020080010842108421084210842308c2308c2308c2308c2a0a82a0a8210842d08800084210b422000210842d08800084210b422000210b42d088000b42d0b4220002c0b0290a0280a00300020080200800108c2308c2308c210842108421084210842a0ac2b08020080010882208820080010882208820080010882208822080010042a0ac2b08020080010882208820080010882208822080010882208822080010042a08c2308c2308c2308c2308c2a0a8290a4280a0280082208822088200042208822088200042709c26098260982609826094250942509024090020040008020080200042308c2308c2308c210842108421084220882208800080200802000421080200802000401 [root1] [] = true := by
  decide +kernel
theorem quota_le_q1 (i : Nat) (hi : i < 1024) :
    quota (entry db1 i) ≤ ∑ z ∈ (Icc 1 545).erase 273,
      price (parity (entry db1 i)) (mask (entry db1 i)) z := by
  have aux (n : Nat) (h : checkRows db1 n = true) (j : Nat) (hj : j < n) :
      checkRow (entry db1 j) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (checkRows db1 n && checkRow (entry db1 n)) = true at h
      rw [Bool.and_eq_true] at h
      by_cases hnj : n = j
      · exact hnj ▸ h.2
      · exact ih h.1 (by omega)
  have h := aux 1024 checked1 i hi
  have force_eq {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
  simp only [checkRow, force_eq, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  have H : ((range 546).erase 273).erase 0 = (Icc 1 545).erase 273 := by
    ext x
    simp
    omega
  rcases h with h | h
  · rw [h]
    exact Nat.zero_le _
  rwa [tally_eq, H] at h

theorem root_fits1 {A : Finset Nat} (hA : A ⊆ Icc 1 545) (h273 : 273 ∉ A)
    (h₁ : (A.filter fun x => x < 273 ∧ x % 2 = 1).card = 15)
    (h₂ : (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 6)
    (h₃ : (A.filter fun x => x > 273 ∧ x % 2 = 1).card = 4)
    (h₄ : (A.filter fun x => x > 273 ∧ x % 2 = 0).card = 0) :
    Fits root1 A := by
  let L₁ := A.filter fun x => x < 273 ∧ x % 2 = 1
  let L₀ := A.filter fun x => x < 273 ∧ x % 2 = 0
  let H₁ := A.filter fun x => x > 273 ∧ x % 2 = 1
  let H₀ := A.filter fun x => x > 273 ∧ x % 2 = 0
  have ha : L₁ ∪ (L₀ ∪ (H₁ ∪ (H₀ ∪ ∅))) = A := by
    ext x
    simp only [L₁, L₀, H₁, H₀, mem_union, mem_filter, notMem_empty, or_false]
    by_cases hx : x ∈ A
    · have hne : x ≠ 273 := by rintro rfl; contradiction
      simp only [hx, true_and, iff_true]
      omega
    · simp [hx]
  have hz : H₀ = ∅ := Finset.card_eq_zero.mp h₄
  simp only [hz, union_empty] at ha
  have hb : L₁ ∪ (L₀ ∪ (H₁ ∪ ∅)) = A := by simpa using ha
  rw [← hb]
  refine .cons h₁ ?_ ?_ (.cons h₂ ?_ ?_ (.cons h₃ ?_ (disjoint_empty_right _) .nil))
  all_goals
    first
    | intro x hx
      obtain ⟨h, hside, hpar⟩ := mem_filter.mp hx
      have := mem_Icc.mp (hA h)
      simp only [InCell]
      omega
    | apply disjoint_left.mpr
      intro x hx hy
      simp only [L₁, L₀, H₁, mem_filter, mem_union, notMem_empty, or_false] at hx hy
      omega

theorem closed1 {A : Finset Nat}
    (hs : ∀ {pre suf : List Cell} {c : Cell}, Fits (pre ++ c :: suf) A → maySplit c = true →
      ∃ u ∈ children pre suf c, Fits u A)
    (hk : ∀ i : Nat, i < 1024 → ∀ L : List Cell, Fits L A → kill (entry db1 i) L = false)
    (hroot : Fits root1 A) : False := by
  have h : ∃ L ∈ [root1], Fits L A := ⟨root1, by simp, hroot⟩
  have h := shard_sound hs hk shard1 h
  obtain ⟨_, hmem, _⟩ := h
  exact List.not_mem_nil hmem

theorem noCoveredQ4 (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h273 : 273 ∉ B)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) : ¬ Profile4 B := by
  rintro ⟨h₁, h₂, h₃, h₄⟩
  have ha : B.erase 546 ⊆ Icc 1 545 := by
    intro x hx
    obtain ⟨hne, hm⟩ := mem_erase.mp hx
    obtain ⟨hlo, hhi⟩ := hB x hm
    exact mem_Icc.mpr ⟨hlo, by omega⟩
  have hr := root_fits1 ha (fun h => h273 (mem_erase.mp h).2) h₁ h₂ h₃ h₄
  refine closed1 (fun hf _ => split_fits hf) ?_ hr
  intro i hi S hf
  have hp := quota_le_q1 i hi
  have ht := TerminalTokens546.cover
    (price (parity (entry db1 i)) (mask (entry db1 i))) B hB h273 hc
  have bound := hp.trans ((Nat.le_add_right _ _).trans
    (ht.trans (capacity_bound hf (fun x hx => (hB x (mem_erase.mp hx).2).2) _ _)))
  have fe {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
  apply Bool.eq_false_iff.mpr
  simp only [kill, fe]
  exact fun h => Nat.not_lt_of_le bound (Nat.ble_eq.mp h)

#print axioms noCoveredQ4

end ClassicalSchur.TerminalK26OtherQ4
