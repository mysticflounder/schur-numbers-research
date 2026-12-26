/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Terminal710Prices
import ClassicalSchur.Terminal710Tree.All
import ClassicalSchur.Terminal710Split
import ClassicalSchur.Terminal710Bound
import ClassicalSchur.TerminalSmall546
import ClassicalSchur.TerminalInsert546

/-!
# Exclusion of the fourteen-high (7,10) terminal profile

The histogram certificate needs only the cover, the midpoint exclusion and
the four counts. No maximality of the terminal cardinality among proper
words is required.
-/
namespace ClassicalSchur.Terminal710

open Finset TerminalSaturation546 TerminalClosure546

def Profile (B : Finset ℕ) : Prop :=
  let A := B.erase 546
  (A.filter fun x => x < 273 ∧ x % 2 = 1).card = 7 ∧
  (A.filter fun x => x < 273 ∧ x % 2 = 0).card = 4 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 1).card = 10 ∧
  (A.filter fun x => 273 < x ∧ x % 2 = 0).card = 4

theorem noCovered710 (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h273 : 273 ∉ B)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∈ B ∨
      (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
      (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B) : ¬ Profile B := by
  rintro ⟨h₁, h₂, h₃, h₄⟩
  have ha : B.erase 546 ⊆ Icc 1 545 := by
    intro x hx
    obtain ⟨hne, hm⟩ := mem_erase.mp hx
    obtain ⟨hlo, hhi⟩ := hB x hm
    exact mem_Icc.mpr ⟨hlo, by omega⟩
  have hr := root_fits ha (fun h => h273 (mem_erase.mp h).2) h₁ h₂ h₃ h₄
  refine closed (fun hf _ => split_fits hf) ?_ hr
  intro i hi S hf
  have hp := quota_le i hi
  have ht := TerminalTokens546.cover
    (price (parity (entry db i)) (mask (entry db i))) B hB h273 hc
  have bound := hp.trans ((Nat.le_add_right _ _).trans
    (ht.trans (capacity_bound hf (fun x hx => (hB x (mem_erase.mp hx).2).2) _ _)))
  have fe {β : Type} (n : Nat) (f : Nat → β) : force n f = f n := by cases n <;> rfl
  apply Bool.eq_false_iff.mpr
  simp only [kill, fe]
  exact fun h => Nat.not_lt_of_le bound (Nat.ble_eq.mp h)

/-- The terminal set cannot have this profile even without a colouring of its complement. -/
theorem noMaximal710 (B : Finset ℕ) (h546 : 546 ∈ B)
    (hm : Maximal (fun A : Finset ℕ => A ⊆ Icc 1 546 ∧ TerminalInsert546.SF A) B) :
    ¬ Profile B := by
  have hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546 := fun _ hx => mem_Icc.mp (hm.1.1 hx)
  have h273 : 273 ∉ B := fun h => hm.1.2 273 h 273 h (by simpa using h546)
  refine noCovered710 B hB h273 ?_
  intro z hl hu
  refine (TerminalInsert546.coverage B hB hm.1.2 z hl hu).resolve_left ?_
  intro hz
  obtain ⟨hi, hn, hs⟩ := TerminalInsert546.mem_free.mp hz
  exact hn (hm.2 ⟨insert_subset hi hm.1.1, hs⟩ (subset_insert z B) (mem_insert_self _ _))

/-- No proper word with a saturated terminal colour has this profile. -/
theorem noSaturated710 {d : Word}
    (hd : MixedPairCore.Proper 546 d) (hs : Saturated d) :
    ¬ Profile (terminal d) := by
  have hm : 273 ∉ terminal d := fun h =>
    TerminalGrowth546.sf_terminal hd 273 h 273 h (mem_terminal d)
  exact noCovered710 _ (terminal_bounds d) hm
    (fun z hl hu => (hs z hl hu).imp (fun he => mem_sites.mpr ⟨hl, hu, he⟩) id)

end ClassicalSchur.Terminal710
