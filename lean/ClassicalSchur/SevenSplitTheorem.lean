import ClassicalSchur.ModularHighCount545
import ClassicalSchur.SevenSplitFamily
import ClassicalSchur.SevenSplitCount

/-! A single seven-colour split record can realize every permitted count. -/
namespace ClassicalSchur.SevenSplitTheorem

open SevenSplitPaint SevenSplitCount

theorem all_counts (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 37) :
    ∃ ref : ℕ → Fin 7, MixedPairCore.Proper 545 ref ∧ (splitSet ref).card = s ∧
      ∀ b ≤ s*(s+1)/2-1, ∃ w : ℕ → Fin 7,
        MixedPairCore.Proper 545 w ∧ splitSet w = splitSet ref ∧
        (∀ p ∈ splitSet ref, w p = ref p ∧ w (546-p) = ref (546-p)) ∧
        (wrapPairs w).card = b := by
  let k := s-1
  have hk : k ≤ 36 := by dsimp [k]; omega
  have h1 : k+1=s := by dsimp [k]; omega
  have h2 : k+2=s+1 := by dsimp [k]; omega
  have h := family_realize (c := SevenSplitBase.base) (k := k) hk
    SevenSplitBase.base_proper SevenSplitBase.base_split SevenSplitBase.base_new
    (fun c => (wrapPairs c).card) (SevenSplitWeights.weight k)
    (fun b hb => SevenSplitWeights.subset_weights k b hk hb)
    (fun R _ => SevenSplitCount.word_card k R hk)
  simpa only [h1, h2] using h


open ModularHighCount545.General

theorem splitSet_eq_labels (w : ℕ → Fin 7) : splitSet w = splitLabels w := by
  ext p
  simp [splitSet, and_assoc]

theorem wrapPairs_eq_modularPairs (w : ℕ → Fin 7) : wrapPairs w = modularPairs w := by
  ext ⟨x,y⟩
  rw [mem_wrapPairs, modularPairs_spec]
  unfold Wrap
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,e.trans f⟩,
    fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,e.symm.trans f⟩⟩

/-- Exact range under a single record, using the same counts as the upper bound. -/
theorem spectrum (s : ℕ) (hs : 1 ≤ s) (hu : s ≤ 37) :
    ∃ ref : ℕ → Fin 7, MixedPairCore.Proper 545 ref ∧ (splitLabels ref).card = s ∧
      ∀ b : ℕ, (∃ w : ℕ → Fin 7, MixedPairCore.Proper 545 w ∧
        splitLabels w = splitLabels ref ∧
        (∀ p ∈ splitLabels ref, w p = ref p ∧ w (546-p) = ref (546-p)) ∧
        (modularPairs w).card = b) ↔ b ≤ s*(s+1)/2-1 := by
  have h := all_counts s hs hu
  simp only [splitSet_eq_labels, wrapPairs_eq_modularPairs] at h
  obtain ⟨ref,hp,hc,hex⟩ := h
  refine ⟨ref,hp,hc,fun b => ⟨?_, hex b⟩⟩
  rintro ⟨w,hw,he,_,rfl⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (countHigh w (splitLabels w))
    ⟨w 1, Finset.mem_univ _⟩
  have hle := high_count_bound_add hw j (fun i => hj i (Finset.mem_univ _))
  have hs' : (splitLabels w).card = s := (congrArg Finset.card he).trans hc
  rw [hs'] at hle
  omega

end ClassicalSchur.SevenSplitTheorem
