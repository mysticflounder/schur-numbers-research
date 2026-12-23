/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ReflectionWrap
import ClassicalSchur.Lift
import Mathlib.Tactic

/-! Local forcing and reflected single-site repair for Schur colourings. -/

namespace ClassicalSchur

/-- If every colour other than `chosen` occurs on a known pair summing to
`z`, any proper extension must use `chosen` at `z`. -/
theorem forced_colour_of_blocking_pairs {k N z : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring N c) (hz : z ≤ N) (chosen : Fin k)
    (hblocked : ∀ color, color ≠ chosen →
      ∃ x y, 0 < x ∧ 0 < y ∧ x + y = z ∧ c x = color ∧ c y = color) :
    c z = chosen := by
  by_contra hne
  obtain ⟨x, y, hx, hy, hsum, hcx, hcy⟩ := hblocked (c z) hne
  have hsame : c x = c y := hcx.trans hcy.symm
  have hnot := hc x y hx hy (by omega) hsame
  apply hnot
  rw [hsum, hcx]

/-- If `d + p = z` and `d` is fixed to the colour at `z`, a proper
extension cannot use that colour at `p`. -/
theorem forced_tail_delete {k N d p z : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring N c) (hd : 0 < d) (hp : 0 < p)
    (hsum : d + p = z) (hz : z ≤ N) (hcolor : c d = c z) :
    c p ≠ c z := by
  intro heq
  have hsame : c d = c p := hcolor.trans heq.symm
  have hnot := hc d p hd hp (by omega) hsame
  exact hnot (by rw [hsum, ← hcolor])

/-- If the surviving domain contains only `chosen` after deleting the
colour at the forced site, the later site is forced to `chosen`. -/
theorem forced_tail_singleton {k N d p z : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring N c) (hd : 0 < d) (hp : 0 < p)
    (hsum : d + p = z) (hz : z ≤ N) (hcolor : c d = c z)
    (chosen : Fin k) (hdomain : c p = c z ∨ c p = chosen) : c p = chosen := by
  exact hdomain.resolve_left (forced_tail_delete hc hd hp hsum hz hcolor)

/-- A same-colour pair at `x,y` with `2*x+y=M` identifies the reflected
partner of `x` about the sum `M-x` with the same colour as `x`. -/
theorem reflection_pair_obstruction {k M x y : ℕ} {c : ℕ → Fin k}
    (hxy : c x = c y) (hsum : 2 * x + y = M) :
    c x = c ((M - x) - x) := by
  have heq : (M - x) - x = y := by omega
  simpa [heq] using hxy

/-- Under a sum-free colour class `A` containing `-s`, adding `s` to that
class is sum-free exactly when `s` is not a sum of two elements of `A`.
The proof includes repeated summands. -/
theorem sumFree_insert_neg_member_iff {G : Type*} [AddCommGroup G]
    (A : Set G) (s : G) (hA : GroupSumFree A) (hneg : -s ∈ A) :
    GroupSumFree (insert s A) ↔ ¬ ∃ x ∈ A, ∃ y ∈ A, x + y = s := by
  constructor
  · intro hs ⟨x, hx, y, hy, hsum⟩
    apply hs x (Set.mem_insert_of_mem s hx) y (Set.mem_insert_of_mem s hy)
    simp [hsum]
  · intro hpair x hx y hy hsum
    simp only [Set.mem_insert_iff] at hx hy hsum
    rcases hx with hx | hx
    · subst x
      rcases hy with hy | hy
      · subst y
        rcases hsum with h | h
        · have hz : s = 0 := by simpa using h
          subst s
          have hzero : (0 : G) ∈ A := by simpa using hneg
          exact hA 0 hzero 0 hzero (by simpa using hzero)
        · apply hpair
          exact ⟨-s, hneg, s + s, h, by abel⟩
      · rcases hsum with h | h
        · have hy0 : y = 0 := by simpa using h
          subst y
          exact hA (-s) hneg 0 hy (by simpa using hneg)
        · exact hA (-s) hneg (s + y) h (by simpa using hy)
    · rcases hy with hy | hy
      · subst y
        rcases hsum with h | h
        · have hx0 : x = 0 := by simpa using h
          subst x
          exact hA (-s) hneg 0 hx (by simpa using hneg)
        · exact hA (-s) hneg (x + s) h (by simpa [add_comm] using hx)
      · rcases hsum with h | h
        · exact hpair ⟨x, hx, y, hy, h⟩
        · exact hA x hx y hy h

#print axioms ClassicalSchur.forced_colour_of_blocking_pairs
#print axioms ClassicalSchur.forced_tail_delete
#print axioms ClassicalSchur.forced_tail_singleton
#print axioms ClassicalSchur.reflection_pair_obstruction
#print axioms ClassicalSchur.sumFree_insert_neg_member_iff

/-- Nonzero elements of a given colour form a modular colour class. -/
def nonzeroColourClass {G C : Type*} [Zero G] (c : G → C) (a : C) : Set G :=
  {x | x ≠ 0 ∧ c x = a}

/-- Recolouring `s` with the colour of `-s` repairs all modular classes
if deleting `s` removes every original violation and the receiving class has
no pair summing to `s`. This covers both equal and unequal summands. -/
theorem reflection_recolour_repair_iff {G C : Type*} [AddCommGroup G]
    [DecidableEq G] [DecidableEq C] (c : G → C) (s : G) (hs : s ≠ 0)
    (hdiff : c s ≠ c (-s))
    (hdelete : ∀ a, GroupSumFree (nonzeroColourClass c a \ {s})) :
    (∀ a, GroupSumFree (nonzeroColourClass (Function.update c s (c (-s))) a)) ↔
      ¬ ∃ x ∈ nonzeroColourClass c (c (-s)),
          ∃ y ∈ nonzeroColourClass c (c (-s)), x + y = s := by
  let A := nonzeroColourClass c (c (-s))
  have hnot : s ∉ A := by simp [A, nonzeroColourClass, hdiff]
  have hneg : -s ∈ A := by
    simp [A, nonzeroColourClass, hs]
  have hA : GroupSumFree A := by
    have hh := hdelete (c (-s))
    intro x hx y hy hxy
    apply hh x ⟨hx, ?_⟩ y ⟨hy, ?_⟩ ⟨hxy, ?_⟩
    · simpa using fun heq : x = s => hnot (heq ▸ hx)
    · simpa using fun heq : y = s => hnot (heq ▸ hy)
    · simpa using fun heq : x + y = s => hnot (heq ▸ hxy)
  have hclass : nonzeroColourClass (Function.update c s (c (-s))) (c (-s)) = insert s A := by
    ext x
    by_cases hx : x = s
    · subst x
      simp [nonzeroColourClass, hs]
    · simp [nonzeroColourClass, A, hx]
  constructor
  · intro hclasses
    have hsf : GroupSumFree (insert s A) := by rw [← hclass]; exact hclasses _
    exact (sumFree_insert_neg_member_iff A s hA hneg).mp hsf
  · intro hpair a
    by_cases ha : a = c (-s)
    · subst a
      rw [hclass]
      exact (sumFree_insert_neg_member_iff A s hA hneg).mpr hpair
    · have hsub : nonzeroColourClass (Function.update c s (c (-s))) a ⊆
          nonzeroColourClass c a \ {s} := by
        intro x hx
        simp only [nonzeroColourClass, Set.mem_ofPred_eq] at hx
        have hxs : x ≠ s := by
          intro heq
          subst x
          simp [Function.update_self] at hx
          exact ha hx.2.symm
        refine ⟨⟨hx.1, ?_⟩, by simpa using hxs⟩
        simpa [Function.update_of_ne hxs] using hx.2
      have hf := hdelete a
      intro x hx y hy hxy
      exact hf x (hsub hx) y (hsub hy) (hsub hxy)

#print axioms ClassicalSchur.reflection_recolour_repair_iff

/-- If every monochromatic modular triple touches `s`, deleting `s` makes
every original colour class sum-free. -/
theorem delete_hit_site_sumFree {G C : Type*} [AddCommGroup G] [DecidableEq G]
    (c : G → C) (s : G)
    (hhit : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      c x = c y → c (x + y) = c x → x = s ∨ y = s ∨ x + y = s) :
    ∀ a, GroupSumFree (nonzeroColourClass c a \ {s}) := by
  intro a x hx y hy hxy
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, nonzeroColourClass,
    Set.mem_ofPred_eq] at hx hy hxy
  have hs := hhit x y hx.1.1 hy.1.1 hxy.1.1
    (hx.1.2.trans hy.1.2.symm) (hxy.1.2.trans hx.1.2.symm)
  rcases hs with h | h | h
  · exact hx.2 h
  · exact hy.2 h
  · exact hxy.2 h

/-- The one-site reflected repair criterion, given the precise condition
that every original monochromatic modular triple touches the changed site. -/
theorem reflection_recolour_of_hit_site_iff {G C : Type*} [AddCommGroup G]
    [DecidableEq G] [DecidableEq C] (c : G → C) (s : G) (hs : s ≠ 0)
    (hdiff : c s ≠ c (-s))
    (hhit : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      c x = c y → c (x + y) = c x → x = s ∨ y = s ∨ x + y = s) :
    (∀ a, GroupSumFree (nonzeroColourClass (Function.update c s (c (-s))) a)) ↔
      ¬ ∃ x ∈ nonzeroColourClass c (c (-s)),
          ∃ y ∈ nonzeroColourClass c (c (-s)), x + y = s :=
  reflection_recolour_repair_iff c s hs hdiff (delete_hit_site_sumFree c s hhit)

#print axioms ClassicalSchur.delete_hit_site_sumFree
#print axioms ClassicalSchur.reflection_recolour_of_hit_site_iff

/-- A single unordered monochromatic modular summand pair necessarily touches
`s`, so its reflected recolouring has the receiving-pair-sum criterion. -/
theorem reflection_recolour_unique_pair_iff {G C : Type*} [AddCommGroup G]
    [DecidableEq G] [DecidableEq C] (c : G → C) (s r : G) (hs : s ≠ 0)
    (hdiff : c s ≠ c (-s))
    (hunique : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      c x = c y → c (x + y) = c x →
        (x = s ∧ y = r) ∨ (x = r ∧ y = s)) :
    (∀ a, GroupSumFree (nonzeroColourClass (Function.update c s (c (-s))) a)) ↔
      ¬ ∃ x ∈ nonzeroColourClass c (c (-s)),
          ∃ y ∈ nonzeroColourClass c (c (-s)), x + y = s := by
  apply reflection_recolour_of_hit_site_iff c s hs hdiff
  intro x y hx hy hxy heq hsum
  rcases hunique x y hx hy hxy heq hsum with ⟨h, _⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

#print axioms ClassicalSchur.reflection_recolour_unique_pair_iff

/-- Modular properness is the sum-freeness of every nonzero colour class. -/
theorem modSchurColoring_iff_nonzeroColourClass {n k : ℕ} (c : ZMod n → Fin k) :
    ModSchurColoring n c ↔ ∀ a, GroupSumFree (nonzeroColourClass c a) := by
  constructor
  · intro hc a x hx y hy hxy
    apply hc x y hx.1 hy.1 hxy.1 (hx.2.trans hy.2.symm)
    exact hxy.2.trans hx.2.symm
  · intro hc x y hx hy hxy hcol hsum
    exact hc (c x) x ⟨hx, rfl⟩ y ⟨hy, hcol.symm⟩ ⟨hxy, hsum⟩

/-- The unique unordered natural-number wrap gives precisely the reflected
single-site repair test in `ZMod n`. `hunique` counts doubled pairs and does
not assume uniqueness merely of the wrap output. -/
theorem single_natural_wrap_reflection_repair_iff {n k s r z : ℕ}
    (hn : 0 < n) (c : ℕ → Fin k) (hc : SchurColoring (n - 1) c)
    (hs : 0 < s) (hsn : s < n) (hrn : r < n) (hz : 0 < z)
    (hwrap : s + r = n + z) (hsr : c s = c r) (hzs : c z = c s)
    (hunique : ∀ a b : ℕ, 0 < a → a < n → 0 < b → b < n →
      n < a + b → c a = c b → c (a + b - n) = c a →
        (a = s ∧ b = r) ∨ (a = r ∧ b = s)) :
    let d : ZMod n → Fin k := fun x => c x.val
    let S : ZMod n := s
    ModSchurColoring n (Function.update d S (d (-S))) ↔
      ¬ ∃ x ∈ nonzeroColourClass d (d (-S)),
          ∃ y ∈ nonzeroColourClass d (d (-S)), x + y = S := by
  let : NeZero n := ⟨by omega⟩
  dsimp only
  set d : ZMod n → Fin k := fun x => c x.val
  have hSval : (s : ZMod n).val = s := ZMod.val_natCast_of_lt hsn
  have hS : (s : ZMod n) ≠ 0 := by
    intro heq
    have hv := congrArg ZMod.val heq
    simp only [ZMod.val_zero, hSval] at hv
    omega
  have hdiffNat := (wrap_reflection_mismatches hc hsn hrn hz hwrap hsr hzs).1
  have hdiff : d (s : ZMod n) ≠ d (-(s : ZMod n)) := by
    simpa [d, ZMod.neg_val, hS, hSval] using hdiffNat
  rw [modSchurColoring_iff_nonzeroColourClass]
  apply reflection_recolour_unique_pair_iff d (s : ZMod n) (r : ZMod n) hS hdiff
  intro x y hx hy hxy hcol hsum
  have hxv : x.val ≠ 0 := (ZMod.val_ne_zero x).mpr hx
  have hyv : y.val ≠ 0 := (ZMod.val_ne_zero y).mpr hy
  have hxN := ZMod.val_lt x
  have hyN := ZMod.val_lt y
  have hxyv : (x + y).val ≠ 0 := (ZMod.val_ne_zero (x + y)).mpr hxy
  have hxyval : (x + y).val = (x.val + y.val) % n := ZMod.val_add x y
  have hcolNat : c x.val = c y.val := hcol
  have hsumNat : c ((x.val + y.val) % n) = c x.val := by simpa [d, hxyval] using hsum
  by_cases hlt : x.val + y.val < n
  · rw [Nat.mod_eq_of_lt hlt] at hsumNat
    exact False.elim (hc x.val y.val (by omega) (by omega) (by omega) hcolNat hsumNat)
  · have hge : n ≤ x.val + y.val := by omega
    have hmod : (x.val + y.val) % n = x.val + y.val - n := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hxyval, hmod] at hxyv
    rw [hmod] at hsumNat
    have hpairs := hunique x.val y.val (by omega) hxN (by omega) hyN (by omega) hcolNat hsumNat
    rcases hpairs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      constructor
      · calc x = (x.val : ZMod n) := (ZMod.natCast_zmod_val x).symm
          _ = (s : ZMod n) := by rw [ha]
      · calc y = (y.val : ZMod n) := (ZMod.natCast_zmod_val y).symm
          _ = (r : ZMod n) := by rw [hb]
    · right
      constructor
      · calc x = (x.val : ZMod n) := (ZMod.natCast_zmod_val x).symm
          _ = (r : ZMod n) := by rw [ha]
      · calc y = (y.val : ZMod n) := (ZMod.natCast_zmod_val y).symm
          _ = (s : ZMod n) := by rw [hb]

#print axioms ClassicalSchur.single_natural_wrap_reflection_repair_iff

end ClassicalSchur
