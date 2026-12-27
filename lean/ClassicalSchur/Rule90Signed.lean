/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90SignedMerge
import ClassicalSchur.Rule90SignedPack

/-! The two-colour restriction on the signed progression in
`research/rule90-546/intersection.md`, conditional on the 45-site bound. -/

namespace ClassicalSchur.Rule90

open Finset

namespace Signed

theorem check_of_sum {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : x+y ≤ 45) :
    check x y = true := by
  have h := List.all_eq_true.mp packed (x-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hx, row] at h
  have k := List.all_eq_true.mp h (y-1) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel hy] at k

private def left (s : Finset ℕ) (used : ℕ) := s.filter fun i => used.testBit i = false

private theorem packed_card {s : Finset ℕ} {shape : ℕ}
    (hit : ∀ i : ℕ, shape <<< i < (1 <<< 103) → ∃ k ∈ s, (shape <<< i).testBit k = true)
    (fuel i used need : ℕ) (hk : pack shape fuel i used need = true) :
    need ≤ (left s used).card := by
  induction fuel generalizing i used need with
  | zero => simp [pack] at hk; omega
  | succ fuel ih =>
    rw [pack] at hk
    split at hk
    · rename_i h
      simp only [beq_iff_eq] at h
      simp [h]
    · dsimp only at hk
      split at hk
      · contradiction
      · rename_i h
        split at hk
        · rename_i hd
          let m := shape <<< i
          have hm : m &&& used = 0 := eq_of_beq hd
          have hi := ih (i+1) (used ||| m) (need-1) hk
          have hs : left s (used ||| m) ⊂ left s used := by
            refine ⟨?_, ?_⟩
            · intro k kMem
              simp only [left, mem_filter, Nat.testBit_or, Bool.or_eq_false_iff] at kMem ⊢
              exact ⟨kMem.1, kMem.2.1⟩
            · obtain ⟨k, ks, km⟩ := hit i (by omega)
              have ku := congrArg (fun q : ℕ => q.testBit k) hm
              change m.testBit k = true at km
              simp [Nat.testBit_and, km] at ku
              intro hsub
              have k' := hsub (show k ∈ left s used from mem_filter.mpr ⟨ks, ku⟩)
              simp [left, Nat.testBit_or, km] at k'
          have := card_lt_card hs
          omega
        · exact ih (i+1) used need hk

variable {c : ℕ → Fin 5} {r t : Fin 5}

def chosen (c : ℕ → Fin 5) (r t : Fin 5) (j : ℕ) :=
  c (signedSite j) = r ∨ c (signedSite j) = t

def outside (c : ℕ → Fin 5) (r t : Fin 5) : Finset ℕ :=
  (range 103).filter (fun j => c (signedSite j) ≠ r ∧ c (signedSite j) ≠ t)

private def inside (c : ℕ → Fin 5) (r t : Fin 5) (shape i : ℕ) :=
  ∀ j : ℕ, shape.testBit j = true → i+j < 103 ∧ chosen c r t (i+j)

private def forces (c : ℕ → Fin 5) (r t : Fin 5) (shape p : ℕ) :=
  ∀ i, inside c r t shape i → i+p < 103 ∧ c (signedSite (i+p)) = t

private theorem lift_forces {u p : ℕ} (h : forces c r t u p) (k : ℕ) :
    forces c r t (u <<< k) (k+p) := by
  intro i hin
  rw [← Nat.add_assoc]
  apply h
  intro j hj
  rw [Nat.add_assoc]
  apply hin
  simp [Nat.testBit_shiftLeft, hj]

private theorem joined (hc : Proper D c) {u v p q b : ℕ}
    (h : forces c r t u p) (k : forces c r t v q)
    (hb : 1 ≤ b) (hb' : b ≤ 45) (hbt : c (8*b)=t)
    (hpq : p+b=q ∨ q+b=p) (hok : ok (u ||| v) = true) :
    8 ≤ (outside c r t).card := by
  have hit : ∀ i : ℕ, (u ||| v) <<< i < (1 <<< 103) →
      ∃ j ∈ outside c r t, ((u ||| v) <<< i).testBit j = true := by
    intro i hlt
    by_contra hnone
    have hi : inside c r t (u ||| v) i := by
      intro j hj
      have hbit : ((u ||| v) <<< i).testBit (i+j) = true := by
        simp [Nat.testBit_shiftLeft, hj]
      have hij : i+j < 103 := by
        by_contra! hge
        rw [Nat.one_shiftLeft] at hlt
        have lt := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hge)
        rw [Nat.testBit_lt_two_pow lt] at hbit
        contradiction
      refine ⟨hij, ?_⟩
      by_contra hbad
      simp only [chosen, not_or] at hbad
      exact hnone ⟨i+j, mem_filter.mpr ⟨mem_range.mpr hij, hbad⟩, hbit⟩
    obtain ⟨hp, hpc⟩ := h i fun j hj => hi j (by simp [Nat.testBit_or, hj])
    obtain ⟨hq, hqc⟩ := k i fun j hj => hi j (by simp [Nat.testBit_or, hj])
    exact signedSite_forbid hc hp hq hb hb' (by omega) (hpc.trans hbt.symm) (hqc.trans hbt.symm)
  have hle := packed_card hit 103 0 0 8 hok
  simpa [left] using hle

private theorem pivot (hc : Proper D c) {p a b d e f : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hd' : d ≤ 45) (he' : e ≤ 45) (hf' : f ≤ 45)
    (hpd : p+d=a ∨ a+d=p) (hpe : p+e=b ∨ b+e=p) (hab : a+f=b ∨ b+f=a)
    (hr : c (8*d)=r) (hr' : c (8*e)=r) (ht : c (8*f)=t) :
    forces c r t (tri p a b) p := by
  intro i hin
  have bit (j : ℕ) : (1 <<< j : ℕ).testBit j = true := by
    simp [Nat.testBit_shiftLeft]
  obtain ⟨hp, hp'⟩ := hin p (by simp [tri, Nat.testBit_or, bit])
  obtain ⟨ha, ha'⟩ := hin a (by simp [tri, Nat.testBit_or, bit])
  obtain ⟨hb, hb'⟩ := hin b (by simp [tri, Nat.testBit_or, bit])
  refine ⟨hp, ?_⟩
  rcases hp' with hpr | hpt
  · have hat : c (signedSite (i+a)) = t := by
      rcases ha' with har | hat
      · exact (signedSite_forbid hc hp ha hd hd' (by omega)
          (hpr.trans hr.symm) (har.trans hr.symm)).elim
      · exact hat
    have hbt : c (signedSite (i+b)) = t := by
      rcases hb' with hbr | hbt
      · exact (signedSite_forbid hc hp hb he he' (by omega)
          (hpr.trans hr'.symm) (hbr.trans hr'.symm)).elim
      · exact hbt
    exact (signedSite_forbid hc ha hb hf hf' (by omega)
      (hat.trans ht.symm) (hbt.trans ht.symm)).elim
  · exact hpt

private theorem required (hc : Proper D c) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : x+y ≤ 45)
    (hr : c (8*x)=r)
    (ht : (c (8*y)=r ∧ c (8*(x+y))=t) ∨ (c (8*y)=t ∧ c (8*(x+y))=r)) :
    8 ≤ (outside c r t).card := by
  have hcheck := check_of_sum hx hy hu
  simp only [check, Bool.and_eq_true, Bool.or_eq_true] at hcheck
  rcases ht with ⟨hyc,hzc⟩ | ⟨hyc,hzc⟩
  · have fst : forces c r t (tri x 0 (x+y)) x :=
      pivot hc hx hy (by omega) (by omega) (by omega) hu
        (by omega) (by omega) (by omega) hr hyc hzc
    have snd : forces c r t (tri y 0 (x+y)) y :=
      pivot hc hy hx (by omega) (by omega) (by omega) hu
        (by omega) (by omega) (by omega) hyc hr hzc
    rcases hcheck.1 with (h|h)|h
    · exact joined hc fst (lift_forces fst (x+y)) (by omega) hu hzc (by omega) h
    · exact joined hc fst (lift_forces snd (2*x)) (by omega) hu hzc (by omega) h
    · rw [across, Nat.add_comm y x] at h
      exact joined hc snd (lift_forces fst (2*y)) (by omega) hu hzc (by omega) h
  · have fst : forces c r t (tri 0 x (x+y)) 0 :=
      pivot hc hx (by omega) hy (by omega) hu (by omega)
        (by omega) (by omega) (by omega) hr hzc hyc
    have snd : forces c r t (tri (x+y) 0 y) (x+y) :=
      pivot hc (by omega) hx hy hu (by omega) (by omega)
        (by omega) (by omega) (by omega) hzc hr hyc
    rcases hcheck.2 with h|h
    · exact joined hc fst (lift_forces fst y) hy (by omega) hyc (by omega) h
    · exact joined hc (lift_forces fst x) snd hy (by omega) hyc (by omega) h

theorem outside_card (h4 : NoFour45) (hc : Proper D c) (a b : Fin 5) (hab : a ≠ b) :
    8 ≤ (outside c a b).card := by
  obtain ⟨x,y,hx,hy,hu,u,v,hpair,hr,ht⟩ := merged_triangle h4 hc a b hab
  have h := required hc hx hy hu hr ht
  rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · simpa [outside, and_comm] using h

end Signed

/-- The sites |8i+1| for −68 ≤ i ≤ 34, indexed by i+68. -/
def signedRow : Finset ℕ := (range 103).image signedSite

theorem signedRow_card : signedRow.card = 103 := by
  rw [signedRow, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact signedSite_inj (mem_range.mp hi) (mem_range.mp hj) h

theorem signedRow_subset : signedRow ⊆ D := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact signedSite_mem (mem_range.mp hi)

/-- Two chosen colours cover at most 95 of the 103 signed sites. -/
theorem signedRow_pair_le (h4 : NoFour45) {c : ℕ → Fin 5} (hc : Proper D c)
    (a b : Fin 5) (hab : a ≠ b) :
    (signedRow.filter fun x => c x = a ∨ c x = b).card ≤ 95 := by
  have hh := Signed.outside_card h4 hc a b hab
  have hcard : ((Signed.outside c a b).image signedSite).card =
      (Signed.outside c a b).card := by
    apply card_image_of_injOn
    intro i hi j hj h
    exact signedSite_inj (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) h
  have hsub : (Signed.outside c a b).image signedSite ⊆
      signedRow.filter (fun x => ¬ (c x = a ∨ c x = b)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi',hc'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,hi',rfl⟩, not_or.mpr hc'⟩
  have hle := card_le_card hsub
  have hsum := card_filter_add_card_filter_not (s := signedRow) (fun x => c x = a ∨ c x = b)
  rw [signedRow_card] at hsum
  omega

end ClassicalSchur.Rule90
