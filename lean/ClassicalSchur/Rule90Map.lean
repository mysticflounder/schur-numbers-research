/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Base

/-! Rigidity for maps of Schur supports. See `research/rule90-546/README.md` and
`research/rule90-546/intersection.md`. The order of the images is unrestricted,
and a three-point support can map to a doubling pair. -/

namespace ClassicalSchur.Rule90

/-- The image set contains two elements (possibly equal) and their sum. -/
def SupportsSum (a b c : ℕ) : Prop :=
  ∃ u ∈ ({a, b, c} : Finset ℕ), ∃ v ∈ ({a, b, c} : Finset ℕ),
    u + v ∈ ({a, b, c} : Finset ℕ)

/-- A positive-integer map preserving each individual Schur constraint on `S`. -/
structure SupportMap (S : Finset ℕ) (f : ℕ → ℕ) : Prop where
  pos : ∀ x ∈ S, 0 < f x
  edge : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → SupportsSum (f x) (f y) (f (x + y))

private def Options (a b c : ℕ) : Prop :=
  a + b = c ∨ a + c = b ∨ b + c = a ∨
  a + a = b ∨ a + a = c ∨ b + b = a ∨ b + b = c ∨ c + c = a ∨ c + c = b

private theorem options {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : SupportsSum a b c) : Options a b c := by
  obtain ⟨u, hu, v, hv, he⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv he
  unfold Options
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega

private theorem SupportMap.options {S : Finset ℕ} {f : ℕ → ℕ} (h : SupportMap S f)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hs : x + y ∈ S) :
    Options (f x) (f y) (f (x + y)) :=
  Rule90.options (h.pos _ hx) (h.pos _ hy) (h.pos _ hs) (h.edge _ hx _ hy hs)

private def Double (a b : ℕ) : Prop := a + a = b ∨ b + b = a

private theorem double {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Options a a b) :
    Double a b := by
  unfold Options at h
  unfold Double
  omega

private theorem ends {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h₁ : Double a b) (h₂ : Double b d) (h₃ : Options a c d)
    (h₄ : Options a d e) (h₅ : Options b c e) :
    (b = 2 * a ∧ d = 4 * a) ∨ (b = 2 * d ∧ a = 4 * d) := by
  have hne : a ≠ d := by
    intro h
    subst d
    have h₆ := double ha he h₄
    have h₇ : Double a c := by
      unfold Options at h₃
      unfold Double
      omega
    clear h₂ h₃ h₄
    unfold Double at h₁ h₆ h₇
    unfold Options at h₅
    omega
  unfold Double at h₁ h₂
  omega

private theorem firstSix {a b c d e g : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hg : 0 < g)
    (h₁ : Options a a b) (h₂ : Options b b d) (h₃ : Options a c d)
    (h₄ : Options a d e) (h₅ : Options b c e) (h₆ : Options c c g)
    (h₇ : Options a e g) :
    b = 2 * a ∧ c = 3 * a ∧ d = 4 * a ∧ e = 5 * a ∧ g = 6 * a := by
  have h := ends ha hb hc hd he (double ha hb h₁) (double hb hd h₂) h₃ h₄ h₅
  have hg' := double hc hg h₆
  clear h₁ h₂ h₆
  have hc' : 4*c = b ∨ c = b ∨ 2*c = 3*b ∨ 2*c = 5*b ∨ c = 4*b := by
    unfold Options at h₃
    omega
  have he' : 4*e = b ∨ e = b ∨ 2*e = 3*b ∨ 2*e = 5*b ∨ e = 4*b := by
    unfold Options at h₄
    omega
  have hce : (2*c = 3*b ∧ 2*e = 5*b) ∨ (2*c = 5*b ∧ 2*e = 3*b) := by
    clear h h₃ h₄ hg' h₇
    unfold Options at h₅
    omega
  clear hc' he' h₃ h₄ h₅
  unfold Double at hg'
  unfold Options at h₇
  omega

private theorem atSeven {a t : ℕ} (ha : 0 < a)
    (u : Options a (6 * a) t) (v : Options (2 * a) (5 * a) t)
    (w : Options (3 * a) (4 * a) t) : t = 7 * a := by
  unfold Options at u v w
  omega

private theorem atEight {a t : ℕ} (ha : 0 < a)
    (u : Options a (7 * a) t) (v : Options (2 * a) (6 * a) t) : t = 8 * a := by
  unfold Options at u v
  omega

private theorem atNine {a t : ℕ} (ha : 0 < a)
    (u : Options a (8 * a) t) (v : Options (2 * a) (7 * a) t)
    (w : Options (4 * a) (5 * a) t) : t = 9 * a := by
  unfold Options at u v w
  omega

private theorem fromTen {a b c t m : ℕ} (ha : 0 < a) (hm : 10 * a ≤ m)
    (hb : b + a = m) (hc : c + 2 * a = m)
    (u : Options a b t) (v : Options (2 * a) c t) : t = m := by
  unfold Options at u v
  omega

/-- Each positive-integer map preserving the supports of all Schur triples
through at least 6 is a dilation on that interval. -/
theorem interval_dilation {f : ℕ → ℕ} {n : ℕ} (hn : 6 ≤ n)
    (h : SupportMap (Finset.Icc 1 n) f) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    f k = k * f 1 := by
  have pos (i : ℕ) (hi : 1 ≤ i := by omega) (hin : i ≤ n := by omega) :
      0 < f i := h.pos _ (Finset.mem_Icc.mpr ⟨hi, hin⟩)
  have edge (i j : ℕ) (hi : 1 ≤ i := by omega) (hj : 1 ≤ j := by omega)
      (hs : i + j ≤ n := by omega) : Options (f i) (f j) (f (i+j)) :=
    h.options (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
      (Finset.mem_Icc.mpr ⟨hj, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
  have h₁ : 0 < f 1 := pos 1
  obtain ⟨h₂, h₃, h₄, h₅, h₆⟩ := firstSix h₁ (pos 2) (pos 3) (pos 4) (pos 5)
    (pos 6) (edge 1 1) (edge 2 2) (edge 1 3) (edge 1 4) (edge 2 3) (edge 3 3) (edge 1 5)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hsmall : k ≤ 6
    · have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (Nat.one_mul _).symm
      · exact h₂
      · exact h₃
      · exact h₄
      · exact h₅
      · exact h₆
    have split (i : ℕ) (hi : 1 ≤ i := by omega) (hi' : i < k := by omega) :
        Options (i * f 1) ((k-i) * f 1) (f k) := by
      have e : i + (k-i) = k := by omega
      have p := edge i (k-i)
      rw [e, ih i hi' hi (by omega), ih (k-i) (by omega) (by omega) (by omega)] at p
      exact p
    have u := split 1
    rw [Nat.one_mul] at u
    have v := split 2
    by_cases h7 : k = 7
    · subst k
      exact atSeven h₁ u v (split 3)
    by_cases h8 : k = 8
    · subst k
      exact atEight h₁ u v
    by_cases h9 : k = 9
    · subst k
      exact atNine h₁ u v (split 4)
    apply fromTen h₁ (Nat.mul_le_mul_right _ (by omega : 10 ≤ k)) _ _ u v
    · simpa [Nat.add_mul] using congrArg (· * f 1) (show k-1+1 = k by omega)
    · rw [← Nat.add_mul, show k-2+2 = k by omega]

private theorem mem_four_mul {i : ℕ} (hi : i ∈ Finset.Icc 1 136) : 4 * i ∈ D := by
  rw [mem_D]
  rw [Finset.mem_Icc] at hi
  omega

private theorem fourMap {f : ℕ → ℕ} (h : SupportMap D f) :
    SupportMap (Finset.Icc 1 136) (fun i => f (4 * i)) where
  pos i hi := h.pos _ (mem_four_mul hi)
  edge i hi j hj hs := by
    have hsum := mem_four_mul hs
    rw [Nat.mul_add] at hsum
    simpa only [Nat.mul_add] using h.edge _ (mem_four_mul hi) _ (mem_four_mul hj) hsum

private theorem two_doublings {f : ℕ → ℕ} (h : SupportMap D f)
    {x : ℕ} (hx : x ∈ D) (hy : x+x ∈ D) (hz : (x+x)+(x+x) ∈ D) :
    4 * f x = f ((x+x)+(x+x)) ∨ f x = f ((x+x)+(x+x)) ∨
    f x = 4 * f ((x+x)+(x+x)) := by
  have h₁ := double (h.pos _ hx) (h.pos _ hy) (h.options hx hx hy)
  have h₂ := double (h.pos _ hy) (h.pos _ hz) (h.options hy hy hz)
  unfold Double at h₁ h₂
  omega

private theorem anchor {a b d : ℕ} (hd : 0 < d)
    (ha : 4 * a = 7 * d ∨ a = 7 * d ∨ a = 4 * (7 * d))
    (hb : 4 * b = 15 * d ∨ b = 15 * d ∨ b = 4 * (15 * d))
    (he : Options a (2 * d) b) : 4 ∣ d := by
  have h : 4 * a = 7 * d := by
    unfold Options at he
    omega
  exact ⟨2*d-a, by omega⟩

/-- On all multiples of four in D, the images are a common positive
integer multiple of the sites themselves. -/
theorem supportMap_on_four {f : ℕ → ℕ} (h : SupportMap D f) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i ∈ Finset.Icc 1 136, f (4 * i) = (4 * i) * m := by
  have dil (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ 136) : f (4 * i) = i * f 4 :=
    interval_dilation (by decide : 6 ≤ 136) (fourMap h) i hi hu
  have h₇ : 7 ∈ D := by rw [mem_D]; decide
  have h₈ : 8 ∈ D := by rw [mem_D]; decide
  have h₁₅ : 7+8 ∈ D := by rw [mem_D]; decide
  have a := two_doublings h h₇ (by rw [mem_D]; decide) (by rw [mem_D]; decide)
  have b := two_doublings h h₁₅ (by rw [mem_D]; decide) (by rw [mem_D]; decide)
  have e := h.options h₇ h₈ h₁₅
  have hd := h.pos 4 (by rw [mem_D]; decide)
  have h2 : f 8 = 2 * f 4 := dil 2 (by decide) (by decide)
  have h7 : f ((7+7)+(7+7)) = 7 * f 4 := dil 7 (by decide) (by decide)
  have h15 : f (((7+8)+(7+8))+((7+8)+(7+8))) = 15 * f 4 := dil 15 (by decide) (by decide)
  rw [h7] at a
  rw [h15] at b
  rw [h2] at e
  obtain ⟨m, hm⟩ := anchor hd a b e
  refine ⟨m, by omega, ?_⟩
  intro i hi
  obtain ⟨hi, hu⟩ := Finset.mem_Icc.mp hi
  rw [dil i hi hu, hm, ← Nat.mul_assoc, Nat.mul_comm i 4]

/-- The last site of D cannot map below 544, even with collapsed supports. -/
theorem supportMap_lower {f : ℕ → ℕ} (h : SupportMap D f) : 544 ≤ f 544 := by
  obtain ⟨m, hm, he⟩ := supportMap_on_four h
  have h₅ : f 544 = 544 * m := he 136 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
  omega

/-- For positive interval targets [1,n], the sharp threshold is 544. -/
theorem supportMap_threshold (n : ℕ) :
    (∃ f : ℕ → ℕ, SupportMap D f ∧ ∀ x ∈ D, f x ≤ n) ↔ 544 ≤ n := by
  constructor
  · rintro ⟨f, h, hi⟩
    exact (supportMap_lower h).trans (hi 544 (by rw [mem_D]; decide))
  · intro hn
    refine ⟨id, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      exact ((mem_D x).mp hx).1
    · intro x _ y _ _
      exact ⟨x, by simp, y, by simp, by simp⟩
    · intro x hx
      exact ((mem_D x).mp hx).2.1.trans hn

end ClassicalSchur.Rule90
