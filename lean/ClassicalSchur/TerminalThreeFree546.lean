/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalInsert546

/-!
# Free sites when no three sites on one side can enter together

`B` is a sum-free set containing 546. A site is free when it can be inserted on
its own. If no three free sites above 273 can be inserted together, at most five
are free there. If no three below 273 can, their total weight is at most twice
the weight blocked by one site, plus one more site of value at most 136. See
`research/obstruction-closure-matrix/small-certificate/three/README.md`.
-/

namespace ClassicalSchur.TerminalThree546
open Finset TerminalInsert546

variable {B : Finset ℕ}

/-- Three different sites of `S` can be inserted together. -/
def Triple (B S : Finset ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ SF (insert x (insert y (insert z B)))

theorem pair_conflict {x y : ℕ} (hx : x ∈ free B) (hy : y ∈ free B) (hxy : x < y)
    (hfail : ¬ SF (insert x (insert y B))) : y = 2 * x ∨ y - x ∈ B ∨ y + x ∈ B := by
  have hxpos := (mem_Icc.mp (mem_free.mp hx).1).1
  have sx := (mem_free.mp hx).2.2
  have sy := (mem_free.mp hy).2.2
  have hpos (t : ℕ) (ht : t ∈ insert y B) : 1 ≤ t := by
    have hn : t ≠ 0 := by
      rintro rfl
      exact sy 0 ht 0 ht ht
    omega
  rcases insertion_obstruction hpos sy hxpos hfail with
    ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩ | hd
  · have haB := (mem_insert.mp ha).resolve_left (by omega)
    have hbB := (mem_insert.mp hb).resolve_left (by omega)
    exact (sx a (mem_insert_of_mem haB) b (mem_insert_of_mem hbB)
      (by rw [he]; exact mem_insert_self _ _)).elim
  · rcases mem_insert.mp ha with rfl | haB
    · exact Or.inr (Or.inr (by rw [he]; exact (mem_insert.mp hb).resolve_left (by omega)))
    rcases mem_insert.mp hb with rfl | hbB
    · exact Or.inr (Or.inl (by rwa [show b - x = a by omega]))
    exact (sx a (mem_insert_of_mem haB) x (mem_insert_self _ _)
      (by rw [he]; exact mem_insert_of_mem hbB)).elim
  · rcases mem_insert.mp hd with he | hdB
    · exact Or.inl he.symm
    rw [two_mul] at hdB
    exact (sx x (mem_insert_self _ _) x (mem_insert_self _ _) (mem_insert_of_mem hdB)).elim

/-- Three pairwise compatible sites are jointly compatible unless the largest
is the sum of the others. -/
theorem triple_sf {x y z : ℕ} (hxy : x < y) (hyz : y < z) (h1 : SF (insert x (insert y B)))
    (h2 : SF (insert x (insert z B))) (h3 : SF (insert y (insert z B))) (hn : x + y ≠ z) :
    SF (insert x (insert y (insert z B))) := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h1 0 (by simp) 0 (by simp) (by simp)
  intro a ha b hb hab
  simp only [mem_insert] at ha hb hab
  have u : a = x ∨ b = x ∨ a + b = x := by
    by_contra n
    simp only [not_or] at n
    exact h3 a (by simpa using ha.resolve_left n.1) b (by simpa using hb.resolve_left n.2.1)
      (by simpa using hab.resolve_left n.2.2)
  have v : a = y ∨ b = y ∨ a + b = y := by
    by_contra n
    simp only [not_or, ← ne_eq] at n
    have drop {c : ℕ} (hc : c = x ∨ c = y ∨ c = z ∨ c ∈ B) (k : c ≠ y) :
        c ∈ insert x (insert z B) := by
      simp only [mem_insert]
      exact hc.imp_right fun h => h.resolve_left k
    exact h2 a (drop ha n.1) b (drop hb n.2.1) (drop hab n.2.2)
  have w : a = z ∨ b = z ∨ a + b = z := by
    by_contra n
    simp only [not_or, ← ne_eq] at n
    have drop {c : ℕ} (hc : c = x ∨ c = y ∨ c = z ∨ c ∈ B) (k : c ≠ z) :
        c ∈ insert x (insert y B) := by
      simp only [mem_insert]
      exact hc.imp_right fun h => h.imp_right fun h => h.resolve_left k
    exact h1 a (drop ha n.1) b (drop hb n.2.1) (drop hab n.2.2)
  clear ha hb hab h1 h2 h3
  omega

/-! ### Above the midpoint -/

theorem high_card (hs : SF B) (S : Finset ℕ) (hS : S ⊆ free B)
    (hhigh : ∀ x ∈ S, 273 < x) (h : ¬ Triple B S) (hB : ∀ x ∈ B, x ≤ 546) : S.card ≤ 5 := by
  classical
  let adj (x y : ℕ) : Prop := (x < y ∧ y - x ∈ B) ∨ (y < x ∧ x - y ∈ B)
  have asymm (x y : ℕ) : adj x y → adj y x := fun k => k.symm
  have compat {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) (k : ¬ adj x y) :
      SF (insert x (insert y B)) := by
    by_contra hf
    have a := hhigh x hx
    have b := hhigh y hy
    rcases pair_conflict (hS hx) (hS hy) hxy hf with c | c | c
    · have := (mem_Icc.mp (mem_free.mp (hS hy)).1).2
      omega
    · exact k (Or.inl ⟨hxy, c⟩)
    · have := hB _ c
      omega
  have ind {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z)
      (a : ¬ adj x y) (b : ¬ adj x z) (c : ¬ adj y z) : False :=
    h ⟨x, hx, y, hy, z, hz, hxy, hyz, triple_sf hxy hyz (compat hx hy hxy a)
      (compat hx hz (hxy.trans hyz) b) (compat hy hz hyz c) (by
        have := hhigh x hx
        have := hhigh y hy
        have := (mem_Icc.mp (mem_free.mp (hS hz)).1).2
        omega)⟩
  have tri {x y z : ℕ} (hxy : x < y) (hyz : y < z) (a : adj x y) (b : adj x z)
      (c : adj y z) : False := by
    have a' : y - x ∈ B := by rcases a with a | a <;> [exact a.2; omega]
    have b' : z - x ∈ B := by rcases b with b | b <;> [exact b.2; omega]
    have c' : z - y ∈ B := by rcases c with c | c <;> [exact c.2; omega]
    exact hs _ a' _ c' (by rwa [show y - x + (z - y) = z - x by omega])
  have ind' {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z)
      (hyz : y ≠ z) (a : ¬ adj x y) (b : ¬ adj x z) (c : ¬ adj y z) : False := by
    have a' := fun k => a (asymm _ _ k)
    have b' := fun k => b (asymm _ _ k)
    have c' := fun k => c (asymm _ _ k)
    rcases lt_or_gt_of_ne hxy with p | p <;> rcases lt_or_gt_of_ne hxz with q | q <;>
      rcases lt_or_gt_of_ne hyz with r | r
    · exact ind hx hy hz p r a b c
    · exact ind hx hz hy q r b a c'
    · omega
    · exact ind hz hx hy q p b' c' a
    · exact ind hy hx hz p q a' c b
    · omega
    · exact ind hy hz hx r q c a' b'
    · exact ind hz hy hx r p c' b' a'
  have tri' {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z)
      (hyz : y ≠ z) (a : adj x y) (b : adj x z) (c : adj y z) : False := by
    have a' := asymm _ _ a
    have b' := asymm _ _ b
    have c' := asymm _ _ c
    rcases lt_or_gt_of_ne hxy with p | p <;> rcases lt_or_gt_of_ne hxz with q | q <;>
      rcases lt_or_gt_of_ne hyz with r | r
    · exact tri p r a b c
    · exact tri q r b a c'
    · omega
    · exact tri q p b' c' a
    · exact tri p q a' c b
    · omega
    · exact tri r q c a' b'
    · exact tri r p c' b' a'
  by_contra hc
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.mp (by omega)
  have hsum := card_filter_add_card_filter_not (s := S.erase v) (fun x => adj v x)
  rw [card_erase_of_mem hv] at hsum
  rcases (by omega : 2 < ((S.erase v).filter fun x => adj v x).card ∨
      2 < ((S.erase v).filter fun x => ¬ adj v x).card) with k | k
  · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp k
    simp only [mem_filter, mem_erase] at hx hy hz
    refine ind' hx.1.2 hy.1.2 hz.1.2 hxy hxz hyz (fun a => ?_) (fun a => ?_) (fun a => ?_)
    · exact tri' hx.1.1.symm hy.1.1.symm hxy hx.2 hy.2 a
    · exact tri' hx.1.1.symm hz.1.1.symm hxz hx.2 hz.2 a
    · exact tri' hy.1.1.symm hz.1.1.symm hyz hy.2 hz.2 a
  · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp k
    simp only [mem_filter, mem_erase] at hx hy hz
    refine tri' hxy hxz hyz ?_ ?_ ?_ <;> by_contra a
    · exact ind' hv hx.1.2 hy.1.2 hx.1.1.symm hy.1.1.symm hxy hx.2 hy.2 a
    · exact ind' hv hx.1.2 hz.1.2 hx.1.1.symm hz.1.1.symm hxz hx.2 hz.2 a
    · exact ind' hv hy.1.2 hz.1.2 hy.1.1.symm hz.1.1.symm hyz hy.2 hz.2 a

/-! ### Below the midpoint -/

theorem sum_image_le (S : Finset ℕ) (g w : ℕ → ℕ) :
    ∑ z ∈ S.image g, w z ≤ ∑ s ∈ S, w (g s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases h : g a ∈ S.image g
    · rw [insert_eq_of_mem h]; omega
    · rw [sum_insert h]; omega

theorem sum_union_le (S T : Finset ℕ) (w : ℕ → ℕ) :
    ∑ z ∈ S ∪ T, w z ≤ ∑ z ∈ S, w z + ∑ z ∈ T, w z := by
  have := sum_union_inter (s₁ := S) (s₂ := T) (f := w)
  omega

/-- What a chosen low site `x` costs: itself, its half and its distances to members. -/
def cost (A : Finset ℕ) (w : ℕ → ℕ) (x : ℕ) : ℕ :=
  w x + (if x % 2 = 0 then w (x / 2) else 0) +
    ∑ y ∈ A, if y < 2 * x then w (Nat.dist x y) else 0

private theorem blocked_le (w : ℕ → ℕ) {S : Finset ℕ} {x : ℕ} (hx : x ≤ 272)
    (hS : S ⊆ free B) (hle : ∀ t ∈ S, t ≤ x) (hxf : x ∈ free B)
    (hconf : ∀ t ∈ S, t < x → ¬ SF (insert t (insert x B))) :
    ∑ t ∈ S, w t ≤ cost (B.erase 546) w x := by
  classical
  have sub : S ⊆ ({x} ∪ (if x % 2 = 0 then {x / 2} else ∅)) ∪
      ((B.erase 546).filter fun y => y < 2 * x).image fun y => Nat.dist x y := by
    intro t ht
    have ht1 := (mem_Icc.mp (mem_free.mp (hS ht)).1).1
    rcases (hle t ht).eq_or_lt with rfl | hlt
    · simp
    rcases pair_conflict (hS ht) hxf hlt (hconf t ht hlt) with c | c | c
    · refine mem_union_left _ (mem_union_right _ ?_)
      rw [ite_eq_left (by omega)]
      simp only [mem_singleton]
      omega
    · refine mem_union_right _ (mem_image.mpr ⟨x - t, ?_, ?_⟩)
      · exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, c⟩, by omega⟩
      · simp only [Nat.dist]; omega
    · refine mem_union_right _ (mem_image.mpr ⟨x + t, ?_, ?_⟩)
      · exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, c⟩, by omega⟩
      · simp only [Nat.dist]; omega
  refine (sum_le_sum_of_subset sub).trans ?_
  refine (sum_union_le _ _ _).trans (Nat.add_le_add ((sum_union_le _ _ _).trans ?_) ?_)
  · refine Nat.add_le_add (by simp) ?_
    split <;> simp
  · refine (sum_image_le _ _ _).trans ?_
    rw [sum_filter]

/-- Two chosen sites account for all free low sites but one. -/
theorem low_weight (w : ℕ → ℕ) {T : ℕ} (hT : ∀ t, 1 ≤ t → t ≤ 136 → w t ≤ T)
    (S : Finset ℕ) (hS : S ⊆ free B) (hlow : ∀ x ∈ S, x ≤ 272) (h : ¬ Triple B S) :
    ∃ x, 1 ≤ x ∧ x ≤ 272 ∧ ∑ t ∈ S, w t ≤ 2 * cost (B.erase 546) w x + T := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, le_rfl, by norm_num, by simp⟩
  obtain ⟨x, hx, hxm⟩ := S.exists_max_image id hne
  simp only [id] at hxm
  let R := S.filter fun t => t < x ∧ SF (insert t (insert x B))
  have x1 := (mem_Icc.mp (mem_free.mp (hS hx)).1).1
  have split1 := sum_filter_add_sum_filter_not S (fun t => t < x ∧ SF (insert t (insert x B))) w
  have c1 := blocked_le (B := B) w (S := S.filter fun t => ¬ (t < x ∧ SF (insert t (insert x B))))
    (hlow x hx) ((filter_subset _ _).trans hS) (fun t ht => hxm t (mem_filter.mp ht).1) (hS hx)
    fun t ht hlt hsf => (mem_filter.mp ht).2 ⟨hlt, hsf⟩
  change ∑ t ∈ R, w t + _ = _ at split1
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, sum_empty] at split1
    exact ⟨x, x1, hlow x hx, by omega⟩
  obtain ⟨y, hy, hym⟩ := R.exists_max_image id hR
  simp only [id] at hym
  have hy' := mem_filter.mp hy
  have y1 := (mem_Icc.mp (mem_free.mp (hS hy'.1)).1).1
  have split2 := sum_filter_add_sum_filter_not R (fun t => t < y ∧ SF (insert t (insert y B))) w
  have c2 := blocked_le (B := B) w (S := R.filter fun t => ¬ (t < y ∧ SF (insert t (insert y B))))
    (hlow y hy'.1) (((filter_subset _ _).trans (filter_subset _ _)).trans hS)
    (fun t ht => hym t (mem_filter.mp ht).1) (hS hy'.1)
    fun t ht hlt hsf => (mem_filter.mp ht).2 ⟨hlt, hsf⟩
  have c3 : ∑ t ∈ R.filter (fun t => t < y ∧ SF (insert t (insert y B))), w t ≤ T := by
    have sub : R.filter (fun t => t < y ∧ SF (insert t (insert y B))) ⊆
        ({x - y} : Finset ℕ).filter fun t => 1 ≤ t ∧ t ≤ 136 := by
      intro t ht
      obtain ⟨htR, hty, hsf⟩ := mem_filter.mp ht
      obtain ⟨htS, htx, hsf'⟩ := mem_filter.mp htR
      have t1 := (mem_Icc.mp (mem_free.mp (hS htS)).1).1
      have e : t + y = x := by
        by_contra hn
        exact h ⟨t, htS, y, hy'.1, x, hx, hty, hy'.2.1,
          triple_sf hty hy'.2.1 hsf hsf' hy'.2.2 hn⟩
      have := hlow x hx
      exact mem_filter.mpr ⟨mem_singleton.mpr (by omega), t1, by omega⟩
    refine (sum_le_sum_of_subset sub).trans ?_
    rw [sum_filter, sum_singleton]
    split
    · next k => exact hT _ k.1 k.2
    · exact Nat.zero_le _
  rcases le_total (cost (B.erase 546) w x) (cost (B.erase 546) w y) with k | k
  · exact ⟨y, y1, hlow y hy'.1, by omega⟩
  · exact ⟨x, x1, hlow x hx, by omega⟩

end ClassicalSchur.TerminalThree546
