/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.PropagatedCore

/-!
# A strict gain from singleton propagation on twelve sites

Source: `family/propagation.md` in the 2026-12-26 S(6) start-policy audit,
“A strict improvement on an ordinary interval”. Colours A, B, C are 0, 1, 2.
-/

namespace ClassicalSchur.PropagatedExample

open PropagatedCore

def word (i : ℕ) : Fin 3 :=
  if i = 1 ∨ i = 4 ∨ i = 10 then 0 else if i = 2 ∨ i = 3 ∨ i = 11 ∨ i = 12 then 1 else 2

def mask : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 11}

private abbrev D := Finset.Icc 1 12
private abbrev E := schurEdges 12
private noncomputable abbrev R (w : ℕ → Fin 3) := core E D w

/- The probe at each of 6 and 11 replaces the old label by A. -/
private abbrev Out (p i : ℕ) (c : Fin 3) :=
  Excluded E (insert p mask) (Function.update word p 0) i c

private def Held (p i : ℕ) (c : Fin 3) : Prop :=
  ∀ d, d ≠ c → Out p i d

private theorem pin {p i : ℕ} {c : Fin 3}
    (h : i ∈ insert p mask ∧ Function.update word p 0 i = c) : Held p i c :=
  fun _ hd => .pin h.1 (h.2.symm ▸ hd)

private theorem sum {p x y : ℕ} {c : Fin 3} (hx : Held p x c) (hy : Held p y c)
    (hb : 0 < x ∧ 0 < y ∧ x + y ≤ 12) : Out p (x + y) c := by
  apply Excluded.edge (T := {x, y, x+y}) ⟨x, y, hb.1, hb.2.1, hb.2.2, rfl⟩ (by simp)
  intro j hj hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | he
  · exact hx
  · exact hy
  · exact (hne he).elim

private theorem diff {p x y : ℕ} {c : Fin 3} (hx : Held p x c) (hz : Held p (x + y) c)
    (hb : 0 < x ∧ 0 < y ∧ x + y ≤ 12) : Out p y c := by
  apply Excluded.edge (T := {x, y, x+y}) ⟨x, y, hb.1, hb.2.1, hb.2.2, rfl⟩ (by simp)
  intro j hj hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | he | rfl
  · exact hx
  · exact (hne he).elim
  · exact hz

private theorem ten (p : ℕ) (hA : Out p 10 0) (hC : Out p 10 2) : Held p 10 1 := by
  intro d hd
  fin_cases d
  · exact hA
  · exact (hd rfl).elim
  · exact hC

private theorem conflict12 {p : ℕ} (hA : Out p 12 0) (hB : Out p 12 1) (hC : Out p 12 2) :
    ProbeFails E mask word p 0 := by
  refine ⟨12, fun d => ?_⟩
  fin_cases d
  · exact hA
  · exact hB
  · exact hC

private theorem probe11 : ProbeFails E mask word 11 0 := by
  have h1 : Held 11 1 0 := pin (by decide)
  have h2 : Held 11 2 1 := pin (by decide)
  have h5 : Held 11 5 2 := pin (by decide)
  have h6 : Held 11 6 2 := pin (by decide)
  have h11 : Held 11 11 0 := pin (by decide)
  have h10 := ten 11 (diff h1 h11 (by decide)) (sum h5 h5 (by decide))
  exact conflict12 (sum h1 h11 (by decide)) (sum h2 h10 (by decide)) (sum h6 h6 (by decide))

private theorem probe6 : ProbeFails E mask word 6 0 := by
  have h1 : Held 6 1 0 := pin (by decide)
  have h2 : Held 6 2 1 := pin (by decide)
  have h3 : Held 6 3 1 := pin (by decide)
  have h4 : Held 6 4 0 := pin (by decide)
  have h5 : Held 6 5 2 := pin (by decide)
  have h6 : Held 6 6 0 := pin (by decide)
  have h10 := ten 6 (sum h4 h6 (by decide)) (sum h5 h5 (by decide))
  have h7 : Held 6 7 2 := by
    intro d hd
    fin_cases d
    · exact sum h1 h6 (by decide)
    · exact diff h3 h10 (by decide)
    · exact (hd rfl).elim
  exact conflict12 (sum h6 h6 (by decide)) (sum h2 h10 (by decide)) (sum h5 h7 (by decide))

private theorem direct (x y : ℕ) {i : ℕ} {c : Fin 3}
    (h : 0 < x ∧ 0 < y ∧ x + y ≤ 12 ∧ i ∈ ({x, y, x+y} : Finset ℕ) ∧
      ∀ j ∈ ({x, y, x+y} : Finset ℕ), j ≠ i → j ∈ mask ∧ word j = c) :
    ProbeFails E mask word i c :=
  probeFails_of_blocks ⟨x, y, h⟩

theorem mask_resists : Resists (schurEdges 12) mask word := by
  intro i hi c hc
  simp only [mask, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases c <;> try exact (hc (by decide)).elim
  · exact direct 1 1 (by decide)
  · exact direct 1 5 (by decide)
  · exact direct 1 1 (by decide)
  · exact direct 2 6 (by decide)
  · exact direct 1 3 (by decide)
  · exact direct 3 5 (by decide)
  · exact direct 2 2 (by decide)
  · exact direct 4 4 (by decide)
  · exact direct 1 4 (by decide)
  · exact direct 2 3 (by decide)
  · exact probe6
  · exact direct 3 3 (by decide)
  · exact direct 4 4 (by decide)
  · exact direct 3 8 (by decide)
  · exact probe11
  · exact direct 5 6 (by decide)

private theorem proper {w : ℕ → Fin 3}
    (h : ∀ x ∈ D, ∀ y ∈ D, x + y ≤ 12 → w x = w y → w (x + y) ≠ w x) :
    SchurColoring 12 w := by
  intro x y hx hy hxy
  exact h x (Finset.mem_Icc.mpr (by omega)) y (Finset.mem_Icc.mpr (by omega)) hxy

theorem word_proper : SchurColoring 12 word := proper (by decide +kernel)

private abbrev change7 := Function.update word 7 0
private abbrev change12 := Function.update word 12 0
private abbrev change10 := Function.update change12 10 1
private abbrev change9 := Function.update change10 9 0

private theorem step {w f : ℕ → Fin 3} (hw : SchurColoring 12 w) (hf : SchurColoring 12 f)
    (h : (LockedCore.edits D w f).card ≤ 1) :
    R w = R f ∧ ∀ i ∈ R w, f i = w i :=
  core_of_one_edit (proper_schur hw) (proper_schur hf) h

private theorem upper : R word ⊆ mask := by
  have h7 : SchurColoring 12 change7 := proper (by decide +kernel)
  have h12 : SchurColoring 12 change12 := proper (by decide +kernel)
  have h10 : SchurColoring 12 change10 := proper (by decide +kernel)
  have h9 : SchurColoring 12 change9 := proper (by decide +kernel)
  obtain ⟨_, a7⟩ := step word_proper h7 (by decide +kernel)
  obtain ⟨e12, a12⟩ := step word_proper h12 (by decide +kernel)
  obtain ⟨e10, a10⟩ := step h12 h10 (by decide +kernel)
  obtain ⟨_, a9⟩ := step h10 h9 (by decide +kernel)
  have cover : ∀ i ∈ D, i ≠ 7 → i ≠ 12 → i ≠ 10 → i ≠ 9 → i ∈ mask := by decide
  intro i hi
  refine cover i ((core_spec E D word).1 hi) ?_ ?_ ?_ ?_
  · rintro rfl
    exact (by decide : change7 7 ≠ word 7) (a7 7 hi)
  · rintro rfl
    exact (by decide : change12 12 ≠ word 12) (a12 12 hi)
  · rintro rfl
    exact (by decide : change10 10 ≠ change12 10) (a10 10 (e12 ▸ hi))
  · rintro rfl
    exact (by decide : change9 9 ≠ change10 9) (a9 9 (e12.trans e10 ▸ hi))

theorem propagated_exact : core (schurEdges 12) (Finset.Icc 1 12) word = mask :=
  Finset.Subset.antisymm upper ((core_spec E D word).2.2 mask (by decide) mask_resists)

private noncomputable abbrev L := LockedCore.core 12 D word

/-- After excluding the sites in U, the candidate and all possible
same-colour witnesses lie in a sum-free set T. -/
private theorem missing (i : ℕ) (c : Fin 3) (T U : Finset ℕ)
    (h : i ∈ T ∧ c ≠ word i ∧ (∀ j ∈ mask, word j = c → j ∈ T ∨ j ∈ U) ∧
      ∀ x ∈ T, ∀ y ∈ T, x + y ∉ T)
    (hu : ∀ j ∈ U, j ∉ L) : i ∉ L := by
  intro hi
  obtain ⟨hiT, hc, cover, free⟩ := h
  obtain ⟨x, y, _, _, _, _, pins⟩ := (LockedCore.core_spec 12 D word).2.1 i hi c hc
  have hsub : L ⊆ mask := (lockedCore_subset 12 D word).trans upper
  have mem (j : ℕ) (hj : j ∈ ({x, y, x+y} : Finset ℕ)) : j ∈ T := by
    by_cases he : j = i
    · exact he.symm ▸ hiT
    obtain ⟨hjL, hjc⟩ := pins j hj he
    exact (cover j (hsub hjL) hjc).resolve_right (fun huj => hu j huj hjL)
  exact free x (mem x (by simp)) y (mem y (by simp)) (mem (x+y) (by simp))

/-- Only the eight resisting pins need testing for ordinary locks. -/
theorem ordinary_empty : LockedCore.core 12 (Finset.Icc 1 12) word = ∅ := by
  have h6 := missing 6 0 {1, 4, 6} ∅ (by decide) (by simp)
  have h11 := missing 11 0 {1, 4, 11} ∅ (by decide) (by simp)
  have h8 := missing 8 1 {2, 3, 8} {11} (by decide) (by simp [h11])
  have gone : ∀ j ∈ ({6, 8} : Finset ℕ), j ∉ L := by simp [h6, h8]
  have h1 := missing 1 2 {1, 5} {6, 8} (by decide) gone
  have h2 := missing 2 2 {2, 5} {6, 8} (by decide) gone
  have h3 := missing 3 2 {3, 5} {6, 8} (by decide) gone
  have h4 := missing 4 2 {4, 5} {6, 8} (by decide) gone
  have h5 := missing 5 0 {5} {1, 4} (by decide) (by simp [h1, h4])
  have empty : ∀ j ∈ mask, j ∉ L := by simp [mask, h1, h2, h3, h4, h5, h6, h8, h11]
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  exact empty j (upper (lockedCore_subset 12 D word hj)) hj

/-- A proper three-colour Schur word with zero ordinary pins and eight
propagated pins. -/
theorem strict_gain :
    SchurColoring 12 word ∧ LockedCore.core 12 (Finset.Icc 1 12) word = ∅ ∧
    (core (schurEdges 12) (Finset.Icc 1 12) word).card = 8 := by
  rw [propagated_exact]
  exact ⟨word_proper, ordinary_empty, by decide⟩

end ClassicalSchur.PropagatedExample
