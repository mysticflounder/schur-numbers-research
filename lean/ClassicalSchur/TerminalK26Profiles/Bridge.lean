/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Lift

/-! From the odd-site obstruction to an individually admissible odd insertion.
The only input beyond the terminal-set hypotheses is the stated obstruction. -/
namespace OddAudit
open Finset

/-- Contradiction at the interface between the analytic lift and orientation. -/
abbrev NoOddPartition : Prop :=
  ∀ X Y : Finset ℕ, X.card = 19 → Y.card = 6 →
    X ⊆ Icc 1 545 → Y ⊆ Icc 1 545 →
    (∀ x ∈ X, x % 2 = 1) → (∀ y ∈ Y, y % 4 = 2) →
    (∀ f : ℕ → ℕ,
      (∑ z ∈ (Icc 1 545).filter (fun z : ℕ => z % 2 = 1), f z) =
        (∑ x ∈ X, (f x + f (546 - x) + ∑ y ∈ Y, (f (x + y) + f (Nat.dist x y)))) +
          f 273 + ∑ y ∈ Y, f (y / 2)) → False

/-- The four alternatives of terminal-set coverage at one position. -/
abbrev CoveredAt (B : Finset ℕ) (z : ℕ) : Prop :=
  z ∈ B ∨ (∃ a ∈ B, ∃ b ∈ B, a + b = z) ∨
    (∃ a ∈ B, ∃ b ∈ B, a + z = b) ∨ 2 * z ∈ B

theorem no_odd_coverage (hno : NoOddPartition)
    (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hodd : (B.filter fun x => x % 2 = 1).card = 19)
    (hc : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z % 2 = 1 → CoveredAt B z) : False := by
  obtain ⟨X, Y, hx, hy, hX, hY, hxo, hye, h⟩ :=
    lift_odd B hB h546 hcard hodd hc
  exact hno X Y hx hy hX hY hxo hye h

/-- No sum-free hypothesis is needed to find an uncovered odd site. -/
theorem uncovered_odd (hno : NoOddPartition)
    (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hodd : (B.filter fun x => x % 2 = 1).card = 19) :
    ∃ z ∈ Icc 1 545, z % 2 = 1 ∧ ¬ CoveredAt B z := by
  by_contra hn
  refine no_odd_coverage hno B hB h546 hcard hodd ?_
  intro z hl hu ho
  by_contra hu'
  exact hn ⟨z, mem_Icc.mpr ⟨hl, by omega⟩, ho, hu'⟩

/-- Every odd insertion obtained here is distinct from the midpoint. -/
theorem odd_insertion (hno : NoOddPartition)
    (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546)
    (h546 : 546 ∈ B) (hcard : B.card = 26)
    (hodd : (B.filter fun x => x % 2 = 1).card = 19)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) :
    ∃ z ∈ Icc 1 545, z % 2 = 1 ∧ z ≠ 273 ∧ z ∉ B ∧
      ∀ x ∈ insert z B, ∀ y ∈ insert z B, x + y ∉ insert z B := by
  obtain ⟨z, hz, ho, hu⟩ := uncovered_odd hno B hB h546 hcard hodd
  have hd : 2 * z ∉ B := fun h => hu (.inr (.inr (.inr h)))
  have hm : z ≠ 273 := by
    intro he
    subst z
    exact hd h546
  refine ⟨z, hz, ho, hm, fun h => hu (.inl h), ?_⟩
  have hp : ∀ x ∈ insert z B, 1 ≤ x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_Icc.mp hz).1
    exact (hB x hx).1
  intro x hx y hy hxy
  rcases mem_insert.mp hxy with he | hab
  · have hx' := hp x hx
    have hy' := hp y hy
    exact hu (.inr (.inl ⟨x, (mem_insert.mp hx).resolve_left (by omega),
      y, (mem_insert.mp hy).resolve_left (by omega), he⟩))
  · rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · exact hd (by rwa [two_mul])
    · exact hu (.inr (.inr (.inl ⟨y, hy', _, hab, Nat.add_comm _ _⟩)))
    · exact hu (.inr (.inr (.inl ⟨x, hx', _, hab, rfl⟩)))
    · exact hs x hx' y hy' hab

end OddAudit
