/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Base

/-!
# Signed sites and merging two colours

The signed progression argument of `research/rule90-546/intersection.md`.
We use indices 0 through 102 for the absolute values of 8i + 1 with
−68 ≤ i ≤ 34. A distance in these indices can give either an ordinary
difference or an ordinary sum of the corresponding sites.
-/

namespace ClassicalSchur.Rule90

/-- The classical four-colour upper bound used in the signed progression argument. -/
def NoFour45 : Prop :=
  ∀ f : ℕ → Fin 4, ∃ x y, 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 45 ∧
    f x = f y ∧ f y = f (x+y)

/-- The absolute value of 8(i−68) + 1. -/
def signedSite (i : ℕ) : ℕ :=
  if i < 68 then 543 - 8*i else 8*i - 543

theorem signedSite_mem {i : ℕ} (hi : i < 103) : signedSite i ∈ D := by
  rw [mem_D]
  unfold signedSite
  split <;> omega

theorem signedSite_inj {i j : ℕ} (hi : i < 103) (hj : j < 103)
    (h : signedSite i = signedSite j) : i = j := by
  unfold signedSite at h
  split_ifs at h <;> omega

private theorem multiple_mem {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 45) : 8*d ∈ D := by
  rw [mem_D]
  omega

/-- At a red distance, the endpoints cannot both be red. -/
theorem signedSite_forbid {c : ℕ → Fin 5} (hc : Proper D c) {i j d : ℕ}
    (hi : i < 103) (hj : j < 103) (hd : 1 ≤ d) (hu : d ≤ 45)
    (he : i+d=j ∨ j+d=i) (h1 : c (signedSite i) = c (8*d))
    (h2 : c (signedSite j) = c (8*d)) : False := by
  have h : signedSite i + 8*d = signedSite j ∨ signedSite j + 8*d = signedSite i ∨
      signedSite i + signedSite j = 8*d := by
    unfold signedSite
    split_ifs <;> omega
  have hmi := signedSite_mem hi
  have hmj := signedSite_mem hj
  have hmd := multiple_mem hd hu
  rcases h with h | h | h
  · exact hc _ hmi _ hmd (h.symm ▸ hmj) h1 (by rw [h, h1, h2])
  · exact hc _ hmj _ hmd (h.symm ▸ hmi) h2 (by rw [h, h2, h1])
  · exact hc _ hmi _ hmj (h.symm ▸ hmd) (h1.trans h2.symm) (by rw [h, h1])

/-- Delete the label b by moving the labels above it down by one. -/
private def squeeze (b v : Fin 5) (_hv : v ≠ b) : Fin 4 :=
  ⟨if v < b then v.val else v.val - 1, by split <;> omega⟩

private theorem squeeze_inj {b v w : Fin 5} {hv : v ≠ b} {hw : w ≠ b}
    (h : squeeze b v hv = squeeze b w hw) : v = w := by
  have h' := congrArg Fin.val h
  simp only [squeeze] at h'
  split_ifs at h' <;> omega

private def merge (a b : Fin 5) (hab : a ≠ b) (v : Fin 5) : Fin 4 :=
  if h : v = b then squeeze b a hab else squeeze b v h

private theorem merged_pair {a b u v : Fin 5} {hab : a ≠ b}
    (h : merge a b hab u = merge a b hab v) :
    u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  unfold merge at h
  split_ifs at h with hu hv
  · exact .inl (hu.trans hv.symm)
  · exact .inr (.inr ⟨hu, (squeeze_inj h).symm⟩)
  · exact .inr (.inl ⟨squeeze_inj h, by assumption⟩)
  · exact .inl (squeeze_inj h)

private theorem pair_triangle {a b u v w : Fin 5} {hab : a ≠ b}
    (h : merge a b hab u = merge a b hab v)
    (k : merge a b hab v = merge a b hab w)
    (hn : u = v → u = w → False) :
    (u = a ∨ u = b) ∧ (v = a ∨ v = b) ∧ (w = a ∨ w = b) := by
  have h₁ := merged_pair h
  have h₂ := merged_pair k
  grind

/-- A sum in the merged four-colour word uses both chosen labels. Orient the
summands so the first has the repeated label. -/
theorem merged_triangle (h4 : NoFour45) {c : ℕ → Fin 5} (hc : Proper D c)
    (a b : Fin 5) (hab : a ≠ b) :
    ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x+y ≤ 45 ∧ ∃ r t : Fin 5,
      (r=a ∧ t=b ∨ r=b ∧ t=a) ∧ c (8*x)=r ∧
      ((c (8*y)=r ∧ c (8*(x+y))=t) ∨ (c (8*y)=t ∧ c (8*(x+y))=r)) := by
  obtain ⟨x, y, hx, hy, hxy, h, k⟩ := h4 (fun i => merge a b hab (c (8*i)))
  have hn : c (8*x) = c (8*y) → c (8*x) = c (8*(x+y)) → False := by
    rw [Nat.mul_add]
    exact hc _ (multiple_mem hx (by omega)) _ (multiple_mem hy (by omega))
      (by rw [← Nat.mul_add]; exact multiple_mem (by omega) hxy)
  obtain ⟨hx', hy', hz'⟩ := pair_triangle h k hn
  have hxy' : y+x ≤ 45 := by omega
  rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> rcases hz' with hz' | hz'
  · exact (hn (hx'.trans hy'.symm) (hx'.trans hz'.symm)).elim
  · exact ⟨x,y,hx,hy,hxy,a,b,.inl ⟨rfl,rfl⟩,hx',.inl ⟨hy',hz'⟩⟩
  · exact ⟨x,y,hx,hy,hxy,a,b,.inl ⟨rfl,rfl⟩,hx',.inr ⟨hy',hz'⟩⟩
  · exact ⟨y,x,hy,hx,hxy',b,a,.inr ⟨rfl,rfl⟩,hy',.inr ⟨hx',by rw [Nat.add_comm y, hz']⟩⟩
  · exact ⟨y,x,hy,hx,hxy',a,b,.inl ⟨rfl,rfl⟩,hy',.inr ⟨hx',by rw [Nat.add_comm y, hz']⟩⟩
  · exact ⟨x,y,hx,hy,hxy,b,a,.inr ⟨rfl,rfl⟩,hx',.inr ⟨hy',hz'⟩⟩
  · exact ⟨x,y,hx,hy,hxy,b,a,.inr ⟨rfl,rfl⟩,hx',.inl ⟨hy',hz'⟩⟩
  · exact (hn (hx'.trans hy'.symm) (hx'.trans hz'.symm)).elim

end ClassicalSchur.Rule90
