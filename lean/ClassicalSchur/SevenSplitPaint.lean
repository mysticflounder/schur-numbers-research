import ClassicalSchur.MixedPairCore
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-! Recolour a sum-free interval with one new colour. -/
namespace ClassicalSchur.SevenSplitPaint

def paint (c : ℕ → Fin 7) (F : Finset ℕ) (x : ℕ) : Fin 7 :=
  if x ∈ F then 6 else c x

theorem paint_old {c : ℕ → Fin 7} {F : Finset ℕ} {x : ℕ}
    (h : paint c F x ≠ 6) : paint c F x = c x := by
  simp only [paint] at h ⊢
  split <;> simp_all

theorem paint_in_interval {c : ℕ → Fin 7} {F : Finset ℕ}
    (hc : ∀ x, 1 ≤ x → x ≤ 545 → c x = 6 → 219 ≤ x ∧ x ≤ 436)
    (hF : ∀ x ∈ F, 219 ≤ x ∧ x ≤ 436)
    {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 545) (h : paint c F x = 6) :
    219 ≤ x ∧ x ≤ 436 := by
  by_cases hm : x ∈ F
  · exact hF x hm
  · exact hc x hx hx' (by simpa [paint, hm] using h)

theorem paint_proper {c : ℕ → Fin 7} {F : Finset ℕ}
    (hp : MixedPairCore.Proper 545 c)
    (hc : ∀ x, 1 ≤ x → x ≤ 545 → c x = 6 → 219 ≤ x ∧ x ≤ 436)
    (hF : ∀ x ∈ F, 219 ≤ x ∧ x ≤ 436) :
    MixedPairCore.Proper 545 (paint c F) := by
  intro x y hx hy hsum ⟨hxy, hyz⟩
  by_cases hnew : paint c F x = 6
  · have ix := paint_in_interval hc hF hx (by omega) hnew
    have iy := paint_in_interval hc hF hy (by omega) (hxy ▸ hnew)
    have iz := paint_in_interval hc hF (by omega : 1 ≤ x+y) hsum (hyz ▸ (hxy ▸ hnew))
    omega
  · have ox := paint_old hnew
    have oy := paint_old (by rw [← hxy]; exact hnew)
    have oz := paint_old (by rw [← hyz, ← hxy]; exact hnew)
    exact hp x y hx hy hsum ⟨ox.symm.trans (hxy.trans oy), oy.symm.trans (hyz.trans oz)⟩

/-- High endpoints of the new splits, together with the selected middle pairs. -/
def sites (k : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 545).filter fun x =>
    (401 ≤ x ∧ x ≤ 400+k) ∨
      (219 ≤ x ∧ x ≤ 327 ∧ min x (546-x) ∈ R)

theorem sites_interval {k : ℕ} (hk : k ≤ 36) (R : Finset ℕ) :
    ∀ x ∈ sites k R, 219 ≤ x ∧ x ≤ 436 := by
  intro x hx
  simp only [sites, Finset.mem_filter, Finset.mem_Icc] at hx
  omega

theorem sites_mem_iff {k x : ℕ} (hk : k ≤ 36) (R : Finset ℕ) :
    x ∈ sites k R ↔
      (401 ≤ x ∧ x ≤ 400+k) ∨
      (219 ≤ x ∧ x ≤ 327 ∧ min x (546-x) ∈ R) := by
  simp only [sites, Finset.mem_filter, Finset.mem_Icc]
  by_cases h : min x (546-x) ∈ R <;> simp [h] <;> omega

theorem new_proper (c : ℕ → Fin 7) (k : ℕ) (R : Finset ℕ)
    (hk : k ≤ 36) (hp : MixedPairCore.Proper 545 c)
    (hc : ∀ x, 1 ≤ x → x ≤ 545 → c x = 6 → 219 ≤ x ∧ x ≤ 436) :
    MixedPairCore.Proper 545 (paint c (sites k R)) :=
  paint_proper hp hc (sites_interval hk R)

theorem sites_low {k p : ℕ} (hk : k ≤ 36) (hp : 1 ≤ p ∧ p ≤ 272)
    (R : Finset ℕ) : p ∈ sites k R ↔ 219 ≤ p ∧ p ∈ R := by
  rw [sites_mem_iff hk R, Nat.min_eq_left (by omega : p ≤ 546-p)]
  by_cases h : p ∈ R <;> simp [h] <;> omega

theorem sites_high {k p : ℕ} (hk : k ≤ 36) (hp : 1 ≤ p ∧ p ≤ 272)
    (R : Finset ℕ) : 546-p ∈ sites k R ↔
      (146-k ≤ p ∧ p ≤ 145) ∨ (219 ≤ p ∧ p ∈ R) := by
  have h : 546-(546-p)=p := by omega
  rw [sites_mem_iff hk R, h, Nat.min_eq_right (by omega : p ≤ 546-p)]
  by_cases h : p ∈ R <;> simp [h] <;> omega

theorem paint_split {c : ℕ → Fin 7} {k p : ℕ} (R : Finset ℕ)
    (hk : k ≤ 36) (hp : 1 ≤ p ∧ p ≤ 272)
    (hs : ∀ x, 1 ≤ x → x ≤ 272 → (c x ≠ c (546-x) ↔ x = 182))
    (hn : ∀ x, 1 ≤ x → x ≤ 545 → (c x = 6 ↔ x = 364)) :
    paint c (sites k R) p ≠ paint c (sites k R) (546-p) ↔
      p = 182 ∨ (146-k ≤ p ∧ p ≤ 145) := by
  have hlo := sites_low hk hp R
  have hhi := sites_high hk hp R
  by_cases h182 : p = 182
  · subst p
    have h₁ : 182 ∉ sites k R := by rw [hlo]; omega
    have h₂ : 546-182 ∉ sites k R := by rw [hhi]; omega
    simpa [paint, h₁, h₂] using (hs 182 (by omega) (by omega)).mpr rfl
  · by_cases hX : 146-k ≤ p ∧ p ≤ 145
    · have h₁ : p ∉ sites k R := by rw [hlo]; omega
      have h₂ : 546-p ∈ sites k R := by rw [hhi]; exact Or.inl hX
      have h₃ : c p ≠ 6 := by
        intro h
        have := (hn p hp.1 (by omega)).mp h
        omega
      simp [paint, h₁, h₂, h₃, hX]
    · have heq : (p ∈ sites k R ↔ 546-p ∈ sites k R) := by
        rw [hlo, hhi]
        constructor
        · exact Or.inr
        · intro h
          rcases h with h | h
          · exact False.elim (hX h)
          · exact h
      have hc : c p = c (546-p) := by
        by_contra h
        exact h182 ((hs p hp.1 hp.2).mp h)
      by_cases hm : p ∈ sites k R
      · have hm' := heq.mp hm
        simpa only [paint, ite_eq_left hm, ite_eq_left hm', ne_eq, not_true_eq_false, false_iff] using
          (not_or.mpr ⟨h182, hX⟩)
      · have hm' : 546-p ∉ sites k R := fun h => hm (heq.mpr h)
        simpa only [paint, ite_eq_right hm, ite_eq_right hm', hc, ne_eq, not_true_eq_false, false_iff] using
          (not_or.mpr ⟨h182, hX⟩)

theorem split_colours {c : ℕ → Fin 7} {k p : ℕ} (R T : Finset ℕ)
    (hk : k ≤ 36) (hp : 1 ≤ p ∧ p ≤ 272)
    (h : p = 182 ∨ (146-k ≤ p ∧ p ≤ 145)) :
    paint c (sites k R) p = paint c (sites k T) p ∧
    paint c (sites k R) (546-p) = paint c (sites k T) (546-p) := by
  rcases h with h | h
  · subst p
    have a : 182 ∉ sites k R := by rw [sites_low hk hp R]; omega
    have b : 182 ∉ sites k T := by rw [sites_low hk hp T]; omega
    have d : 546-182 ∉ sites k R := by rw [sites_high hk hp R]; omega
    have e : 546-182 ∉ sites k T := by rw [sites_high hk hp T]; omega
    simp [paint, a, b, d, e]
  · have a : p ∉ sites k R := by rw [sites_low hk hp R]; omega
    have b : p ∉ sites k T := by rw [sites_low hk hp T]; omega
    have d : 546-p ∈ sites k R := by rw [sites_high hk hp R]; exact Or.inl h
    have e : 546-p ∈ sites k T := by rw [sites_high hk hp T]; exact Or.inl h
    simp [paint, a, b, d, e]

def splitSet (c : ℕ → Fin 7) : Finset ℕ :=
  (Finset.Icc 1 272).filter fun p => c p ≠ c (546-p)

theorem splitSet_eq {c : ℕ → Fin 7} {k : ℕ} (R : Finset ℕ)
    (hk : k ≤ 36)
    (hs : ∀ x, 1 ≤ x → x ≤ 272 → (c x ≠ c (546-x) ↔ x = 182))
    (hn : ∀ x, 1 ≤ x → x ≤ 545 → (c x = 6 ↔ x = 364)) :
    splitSet (paint c (sites k R)) = insert 182 (Finset.Icc (146-k) 145) := by
  ext p
  simp only [splitSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨hp, h⟩
    exact (paint_split R hk hp hs hn).mp h
  · intro h
    have hp : 1 ≤ p ∧ p ≤ 272 := by rcases h with h | h <;> omega
    exact ⟨hp, (paint_split R hk hp hs hn).mpr h⟩

theorem splitSet_card {c : ℕ → Fin 7} {k : ℕ} (R : Finset ℕ)
    (hk : k ≤ 36)
    (hs : ∀ x, 1 ≤ x → x ≤ 272 → (c x ≠ c (546-x) ↔ x = 182))
    (hn : ∀ x, 1 ≤ x → x ≤ 545 → (c x = 6 ↔ x = 364)) :
    (splitSet (paint c (sites k R))).card = k+1 := by
  rw [splitSet_eq R hk hs hn, Finset.card_insert_of_notMem (by simp)]
  simp only [Nat.card_Icc]
  omega

theorem high_new {c : ℕ → Fin 7} {k p : ℕ} (R : Finset ℕ)
    (hk : k ≤ 36) (hp : 1 ≤ p ∧ p ≤ 272)
    (hs : ∀ x, 1 ≤ x → x ≤ 272 → (c x ≠ c (546-x) ↔ x = 182))
    (hn : ∀ x, 1 ≤ x → x ≤ 545 → (c x = 6 ↔ x = 364))
    (h : paint c (sites k R) p ≠ paint c (sites k R) (546-p)) :
    paint c (sites k R) (546-p) = 6 := by
  have hl := (paint_split R hk hp hs hn).mp h
  rcases hl with h | h
  · subst p
    have hbase : c 364 = 6 := (hn 364 (by omega) (by omega)).mpr rfl
    by_cases hm : 364 ∈ sites k R <;> simp [paint, hm, hbase]
  · have hm : 546-p ∈ sites k R := (sites_high hk hp R).mpr (Or.inl h)
    simp [paint, hm]

theorem low_old {c : ℕ → Fin 7} {k p : ℕ} (R : Finset ℕ)
    (hk : k ≤ 36) (hp : 1 ≤ p ∧ p ≤ 272)
    (hs : ∀ x, 1 ≤ x → x ≤ 272 → (c x ≠ c (546-x) ↔ x = 182))
    (hn : ∀ x, 1 ≤ x → x ≤ 545 → (c x = 6 ↔ x = 364))
    (h : paint c (sites k R) p ≠ paint c (sites k R) (546-p)) :
    paint c (sites k R) p ≠ 6 := by
  have hl := (paint_split R hk hp hs hn).mp h
  have hlt : p < 219 := by rcases hl with h | h <;> omega
  have hm : p ∉ sites k R := by rw [sites_low hk hp R]; omega
  have hc : c p ≠ 6 := by
    intro h
    have := (hn p hp.1 (by omega)).mp h
    omega
  simpa [paint, hm] using hc

theorem middle_new {c : ℕ → Fin 7} {k z : ℕ} (R : Finset ℕ)
    (hk : k ≤ 36) (hz : 219 ≤ z ∧ z ≤ 327)
    (hn : ∀ x, 1 ≤ x → x ≤ 545 → (c x = 6 ↔ x = 364)) :
    paint c (sites k R) z = 6 ↔ min z (546-z) ∈ R := by
  have hc : c z ≠ 6 := by
    intro h
    have := (hn z (by omega) (by omega)).mp h
    omega
  have hm : z ∈ sites k R ↔ min z (546-z) ∈ R := by
    rw [sites_mem_iff hk R]
    by_cases h : min z (546-z) ∈ R <;> simp [h] <;> omega
  by_cases h : z ∈ sites k R
  · have h' := hm.mp h
    simp [paint, h, h']
  · have h' : min z (546-z) ∉ R := fun h' => h (hm.mpr h')
    simp [paint, h, h', hc]

end ClassicalSchur.SevenSplitPaint
