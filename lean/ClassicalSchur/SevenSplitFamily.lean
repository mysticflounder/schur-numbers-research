import ClassicalSchur.SevenSplitPaint

namespace ClassicalSchur.SevenSplitPaint

/-- Integration principle: a score formula and subset-sum witness yield one
    fixed split record realizing every prescribed score. -/
theorem family_realize {c : ℕ → Fin 7} {k : ℕ} (hk : k ≤ 36)
    (hp : MixedPairCore.Proper 545 c)
    (hs : ∀ x, 1 ≤ x → x ≤ 272 → (c x ≠ c (546-x) ↔ x = 182))
    (hn : ∀ x, 1 ≤ x → x ≤ 545 → (c x = 6 ↔ x = 364))
    (score : (ℕ → Fin 7) → ℕ) (weight : ℕ → ℕ)
    (hex : ∀ b ≤ (k+1)*(k+2)/2-1, ∃ R : Finset ℕ,
      R ⊆ Finset.Icc 219 273 ∧ ∑ r ∈ R, weight r = b)
    (hscore : ∀ R : Finset ℕ, R ⊆ Finset.Icc 219 273 →
      score (paint c (sites k R)) = ∑ r ∈ R, weight r) :
    ∃ ref : ℕ → Fin 7, MixedPairCore.Proper 545 ref ∧ (splitSet ref).card = k+1 ∧
      ∀ b ≤ (k+1)*(k+2)/2-1, ∃ w : ℕ → Fin 7,
        MixedPairCore.Proper 545 w ∧ splitSet w = splitSet ref ∧
        (∀ p ∈ splitSet ref, w p = ref p ∧ w (546-p) = ref (546-p)) ∧
        score w = b := by
  have hc : ∀ x, 1 ≤ x → x ≤ 545 → c x = 6 → 219 ≤ x ∧ x ≤ 436 := by
    intro x hx hx' h
    have h' := (hn x hx hx').mp h
    omega
  refine ⟨paint c (sites k ∅), new_proper c k ∅ hk hp hc,
    splitSet_card ∅ hk hs hn, ?_⟩
  intro b hb
  obtain ⟨R, hR, hsum⟩ := hex b hb
  refine ⟨paint c (sites k R), new_proper c k R hk hp hc, ?_, ?_, ?_⟩
  · rw [splitSet_eq R hk hs hn, splitSet_eq ∅ hk hs hn]
  · intro p hp'
    have hp'' : p ∈ Finset.Icc 1 272 := (Finset.mem_filter.mp hp').1
    have hrange := Finset.mem_Icc.mp hp''
    have hsplit := (Finset.mem_filter.mp hp').2
    have hlabel := (paint_split ∅ hk hrange hs hn).mp hsplit
    exact split_colours R ∅ hk hrange hlabel
  · exact (hscore R hR).trans hsum

end ClassicalSchur.SevenSplitPaint
