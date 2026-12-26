/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalNo710

/-! Exclusion of the size 26 terminal profile with 5 high sites, 14 odd low sites, and 5 odd high sites. -/
namespace ClassicalSchur.TerminalK26OtherQ5
open Finset ClassicalSchur.Terminal710 ClassicalSchur.TerminalSaturation546
open ClassicalSchur.TerminalTokens546

def root1 : List Cell := [⟨1,271,14⟩,⟨2,272,6⟩,⟨275,545,5⟩]
def Profile5 (B : Finset ℕ) : Prop :=
  let A := B.erase 546
  (A.filter fun x => x < 273 ∧ x % 2 = 1).card = 14 ∧
  (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 6 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 1).card = 5 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 0).card = 0

def db1 : Nat := 0x5555555555555555555555555555555555555555555555555554000000000000000000000000000000000000000000000000000000000000000000000000000000000000033eaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001160000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000088000000000000000000000000000000000000000000000000000555555555555555555555555555555555500000000000000000000000000000000000000000000000000004400000000000000000000000000000000002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000000000000000000000000000000000000000000000332aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b555555555555555540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004500000000000000000000000000000000005555555555555555555555555555555555555555555555555555555555555555555500000000000000000000000000000000000885555555555555555540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c000000000000000000000000000000000000000000000000000000000000000000015555555555555555400000000000000000000000000000000000000000000000000008955555555555555555000000000000000000000000000000000155555555555555554555555555555555550000000000000000000000000000000000000000000000000000cfaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa2aaaaaaaaaaaaaaaa8000000000000000000000000000000000000000000000000000aa8000000000000000000000000000000000000000000000000002aaaaaaaaaaaaaaaa800000000000000000000000000000000000000000000000000000000000000000000112aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000003ba0000000000000000000000000000000001555555555555555555555555555555555455555555555555555555555555555555555555555555555555500000000000000000155aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044d5555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555540000000000000000000000000000000000666aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000000000000000000000000000000000000000000000000000000000000002235555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555221
theorem checked1 : checkRows db1 1024 = true := by
  decide +kernel
theorem shard1 : shard db1 481 0x21084210842108421084210842308c2308c230c8320c821084210842d0b42d0b42d0b42d0042308c2308c230800208c2308c2308c200082308c2308c23080020000008c2308c2308c320c8320c82d0b42d0b42d0b42d0b42d0b4310042308c2308c2308c0208c2308c2308c230082308c2308c2308c020000008c2308c0008c23080200802000421084210842108c2308c2308c2308c2308c230002008020080200042108421084210842308c2308c2308c2a08c2308c2308c2308c2308c2308c230c00308c2308c2308c2308c2308c2308c230c0030b42308c210002308c2308c23004010a82308c2308c2308c2308c2308c2308c2e0b80308c2308c2308c2308c2308c2308c300b82e00c2d08c23084000802008020080010042a08c2308c2308c2308c2308c2308c230b82e0b80209c2308c2308c2308c2308c230982f0b82e0b8020a4200802008020004010002008020080200042308c2308c210842108421084210a82d0842100020080200802000422080200802008001088220882008020004220882208020080010042a08c2308c2308c230b02c0b02c0b02c0ac0208020080200800108822080200802000422088220802008001088220882208020004010a82308c2308c2308c2c0b02c0b02c0b02c0ac0208020080200800108822080200802000422088220802008001088220882208020004010a829080200802008001088220882008020004220882208820080010a02709c2709c2709c27098250942509024090020040008020080200800108c2308c2308c21084210842108421088220880008020080200800108420080200802000401 [root1] [] = true := by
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
    (h₁ : (A.filter fun x => x < 273 ∧ x % 2 = 1).card = 14)
    (h₂ : (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 6)
    (h₃ : (A.filter fun x => x > 273 ∧ x % 2 = 1).card = 5)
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

theorem noCoveredQ5 (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h273 : 273 ∉ B)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) : ¬ Profile5 B := by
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

#print axioms noCoveredQ5

end ClassicalSchur.TerminalK26OtherQ5
