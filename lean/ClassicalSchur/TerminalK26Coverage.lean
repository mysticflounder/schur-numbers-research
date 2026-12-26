/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Upper26Result
import ClassicalSchur.TerminalClosure546

/-! Exhaustive parity profiles of a maximal 26-member terminal set. -/
namespace ClassicalSchur.TerminalK26Coverage
open Finset TerminalSaturation546

def Profile (B : Finset ℕ) (q r s : ℕ) : Prop :=
  let A := B.erase 546
  (A.filter fun x => x < 273 ∧ x % 2 = 1).card = r ∧
  (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 25 - q - r ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 1).card = s ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 0).card = q - s

theorem profiles_cover (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hmid : 273 ∉ B)
    (hq : ((B.erase 546).filter fun x => 273 < x).card ≤ 14) :
    ∃ q r s, q ≤ 14 ∧ r ≤ 25 - q ∧ s ≤ q ∧ Profile B q r s := by
  let A := B.erase 546
  let L := A.filter fun x => x < 273
  let H := A.filter fun x => 273 < x
  let q := H.card
  let r := (L.filter fun x => x % 2 = 1).card
  let s := (H.filter fun x => x % 2 = 1).card
  have hA : A.card = 25 := by simp [A, card_erase_of_mem h546, hcard]
  have hside : L.card + H.card = A.card := by
    have ht := card_filter_add_card_filter_not (s := A) (fun x => x < 273)
    have heq : A.filter (fun x => ¬ x < 273) = H := by
      ext x
      simp only [H, mem_filter]
      constructor
      · rintro ⟨hx, hn⟩
        have hne : x ≠ 273 := by intro h; subst x; exact hmid (mem_erase.mp hx).2
        exact ⟨hx, by omega⟩
      · rintro ⟨hx, hn⟩; exact ⟨hx, by omega⟩
    change L.card + (A.filter (fun x => ¬x < 273)).card = A.card at ht
    rw [heq] at ht
    exact ht
  have hlow := card_filter_add_card_filter_not (s := L) (fun x => x % 2 = 1)
  have hhigh := card_filter_add_card_filter_not (s := H) (fun x => x % 2 = 1)
  have hlow0 : L.filter (fun x => ¬x % 2 = 1) = L.filter (fun x => x % 2 = 0) := by
    ext x; simp only [mem_filter]; constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a, by omega⟩
  have hhigh0 : H.filter (fun x => ¬x % 2 = 1) = H.filter (fun x => x % 2 = 0) := by
    ext x; simp only [mem_filter]; constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a, by omega⟩
  rw [hlow0] at hlow
  rw [hhigh0] at hhigh
  refine ⟨q,r,s,?_,?_,?_,?_⟩
  · simpa [q,H,A] using hq
  · dsimp [r,q] at *; omega
  · dsimp [s,q] at *; omega
  · dsimp [Profile, A, L, H, q, r, s] at *
    simp only [filter_filter] at *
    simp only [true_and]
    constructor <;> omega

theorem maximal26_cases (B : Finset ℕ) (hcard : B.card = 26) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B)
    (excluded : ∀ q r s, q ≤ 14 → r ≤ 25 - q → s ≤ q → ¬ Profile B q r s) : False := by
  have hmid : 273 ∉ B := fun h => hm.1.2 273 h 273 h (by simpa using h546)
  have hq : ((B.erase 546).filter fun x => 273 < x).card ≤ 14 := by
    have heq : (B.erase 546).filter (fun x => 273 < x) = TerminalParity1779.highSites 546 B := by
      ext x
      simp only [TerminalParity1779.highSites, mem_filter, mem_erase]
    rw [heq]
    exact Upper26Conclusion.high_at_most_fourteen B hcard h546 hm
  obtain ⟨q,r,s,hq,hr,hs,hp⟩ := profiles_cover B hcard h546 hmid hq
  exact excluded q r s hq hr hs hp

/-- Proper words with a saturated terminal colour have maximal terminal classes. -/
theorem saturated_terminal_maximal {d : Word}
    (hd : MixedPairCore.Proper 546 d) (hs : Saturated d) :
    Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) (TerminalClosure546.terminal d) := by
  refine ⟨⟨filter_subset _ _, TerminalGrowth546.sf_terminal hd⟩, ?_⟩
  intro C hC hsub z hz
  obtain ⟨hz1, hz2⟩ := mem_Icc.mp (hC.1 hz)
  rcases hs z hz1 hz2 with h | h
  · exact mem_sites.mpr ⟨hz1, hz2, h⟩
  rcases h with h | h | h
  · obtain ⟨a, ha, b, hb, eq⟩ := h
    exact (hC.2 a (hsub ha) b (hsub hb) (eq ▸ hz)).elim
  · obtain ⟨a, ha, b, hb, eq⟩ := h
    exact (hC.2 a (hsub ha) z hz (eq ▸ hsub hb)).elim
  · exact (hC.2 z hz z hz (by simpa [two_mul] using hsub h)).elim

theorem saturated26_cases {d : Word}
    (hd : MixedPairCore.Proper 546 d) (hs : Saturated d)
    (hcard : (TerminalClosure546.terminal d).card = 26)
    (excluded : ∀ q r s, q ≤ 14 → r ≤ 25 - q → s ≤ q → ¬ Profile (TerminalClosure546.terminal d) q r s) :
    False := by
  exact maximal26_cases _ hcard (TerminalClosure546.mem_terminal d)
    (saturated_terminal_maximal hd hs) excluded

#print axioms profiles_cover
#print axioms maximal26_cases
#print axioms saturated26_cases
end ClassicalSchur.TerminalK26Coverage
