/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.FutureBlockers

/-!
# Self-supporting peeled cores, one-site-edit invariance, and mirror-disagreement prefix separation

Formalizes the general-`k` structural invariants underlying iterative one-site peeling:

1. **Self-supporting partial colourings & single-edit walk rigidity
   (`SelfSupporting.agrees_of_oneSiteStep`, `SelfSupporting.agrees_of_oneSiteReachable`):**
   A partial colouring `p : ℕ → Option (Fin k)` on `[1, L]` is `SelfSupporting L p` when it is
   proper (`PartialSchurColoring L p`) and every assigned site `i ∈ [1, L]` (`p i = some col`) has
   no proper single-site recolouring `d ≠ col` in `p`. Every proper word `w'` reachable from `w`
   by a finite sequence of proper single-site edits on `[1, L]` (`OneSiteReachable L w w'`)
   continues to agree with `p` at every assigned site.
2. **Unique greatest self-supporting core & confluence of iterative peeling
   (`pinnedCore_selfSupporting`, `subPartial_pinnedCore_of_selfSupporting`,
   `pinnedCore_eq_of_oneSiteReachable`, `peelStep_preserves_pinnedCore`,
   `peel_fixedPoint_eq_pinnedCore`):**
   The pointwise union `pinnedCore L w` of all `SelfSupporting L` sub-assignments of a proper word
   `w` is itself `SelfSupporting L`, is invariant along every `OneSiteReachable L` walk, and equals
   the terminal fixed point of any iterative peeling order that deletes only sites possessing a
   legal alternative colour.
3. **Prefix monotonicity & window mirror-disagreement prefix separation
   (`pinnedCore_prefix_subPartial`, `pinnedMirrorDisagreements_mono`,
   `windowForcedDisagreements_pinnedCore_le_of_oneSiteReachable`,
   `not_oneSiteReachable_prefix_of_windowForcedDisagreements_lt`):**
   Whenever `L ≤ N`, `SchurColoring N u`, and `u`'s length-`L` prefix is reachable from `w` by
   proper single-site edits (`OneSiteReachable L w u`), `pinnedCore L w` embeds into
   `pinnedCore N u`. Consequently, for every nonempty window `W` of reflection axes, the minimum
   pinned mirror disagreement count cannot decrease from `pinnedCore L w` to `pinnedCore N u`, so
   a candidate whose window score strictly exceeds a target word's window score has no length-`L`
   prefix reachable from that target by single-site edits.
-/

namespace ClassicalSchur

open ClassicalSchur.FutureBlockers Finset

section PartialOrder

variable {k : ℕ}

/-- `p` is a sub-assignment of `q` on `[1, L]`: every site in `[1, L]` assigned by `p` receives the
same colour in `q`. -/
def SubPartial (L : ℕ) (p q : ℕ → Option (Fin k)) : Prop :=
  ∀ i ∈ Icc 1 L, ∀ col : Fin k, p i = some col → q i = some col

/-- Full word `w` agrees with partial colouring `p` at every assigned site in `[1, L]`. -/
def AgreesOnPartial (L : ℕ) (p : ℕ → Option (Fin k)) (w : ℕ → Fin k) : Prop :=
  ∀ i ∈ Icc 1 L, ∀ col : Fin k, p i = some col → w i = col

theorem agreesOnPartial_iff_subPartial_some {L : ℕ} {p : ℕ → Option (Fin k)} {w : ℕ → Fin k} :
    AgreesOnPartial L p w ↔ SubPartial L p (fun i => some (w i)) := by
  simp [AgreesOnPartial, SubPartial]

theorem subPartial_refl (L : ℕ) (p : ℕ → Option (Fin k)) : SubPartial L p p :=
  fun _ _ _ h => h

theorem SubPartial.trans {L : ℕ} {p q r : ℕ → Option (Fin k)}
    (hpq : SubPartial L p q) (hqr : SubPartial L q r) : SubPartial L p r :=
  fun i hi col h => hqr i hi col (hpq i hi col h)

theorem subPartial_update_some {L : ℕ} {p q : ℕ → Option (Fin k)}
    (hpq : SubPartial L p q) (i : ℕ) (d : Fin k) :
    SubPartial L (Function.update p i (some d)) (Function.update q i (some d)) := by
  intro j hj col hEq
  by_cases hji : j = i
  · subst j
    rw [Function.update_self] at hEq ⊢
    exact hEq
  · rw [Function.update_of_ne hji] at hEq ⊢
    exact hpq j hj col hEq

/-- `PartialSchurColoring L` is downward-closed under `SubPartial L`. -/
theorem PartialSchurColoring.anti_subPartial {L : ℕ} {p q : ℕ → Option (Fin k)}
    (hpq : SubPartial L p q) (hq : PartialSchurColoring L q) :
    PartialSchurColoring L p := by
  intro x y hx hy hxy col hpx hpy hpz
  have hxI : x ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, by omega⟩
  have hyI : y ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, by omega⟩
  have hzI : x + y ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, hxy⟩
  exact hq x y hx hy hxy col (hpq x hxI col hpx) (hpq y hyI col hpy) (hpq (x + y) hzI col hpz)

theorem PartialSchurColoring.mono_len {L N : ℕ} {p : ℕ → Option (Fin k)}
    (hLN : L ≤ N) (hp : PartialSchurColoring N p) :
    PartialSchurColoring L p :=
  fun x y hx hy hxy => hp x y hx hy (hxy.trans hLN)

/-- A partial colouring `p` on `[1, L]` is **self-supporting** when it is proper and every site
`i ∈ [1, L]` assigned colour `col` has every alternative colour `d ≠ col` blocked within `p`. -/
def SelfSupporting (L : ℕ) (p : ℕ → Option (Fin k)) : Prop :=
  PartialSchurColoring L p ∧
    ∀ i ∈ Icc 1 L, ∀ col : Fin k, p i = some col →
      ∀ d : Fin k, d ≠ col → ¬ PartialSchurColoring L (Function.update p i (some d))

end PartialOrder

/-! ### Single-site-edit walks and invariance of self-supporting cores -/

section OneSiteWalks

variable {k : ℕ}

/-- Two proper words on `[1, L]` differ in at most one position of `[1, L]`. -/
def OneSiteStep (L : ℕ) (w₁ w₂ : ℕ → Fin k) : Prop :=
  SchurColoring L w₁ ∧ SchurColoring L w₂ ∧
    ((Icc 1 L).filter fun x => w₂ x ≠ w₁ x).card ≤ 1

theorem OneSiteStep.symm {L : ℕ} {w₁ w₂ : ℕ → Fin k} (h : OneSiteStep L w₁ w₂) :
    OneSiteStep L w₂ w₁ := by
  refine ⟨h.2.1, h.1, ?_⟩
  have hEq : ((Icc 1 L).filter fun x => w₁ x ≠ w₂ x) =
      ((Icc 1 L).filter fun x => w₂ x ≠ w₁ x) := by
    ext x
    simp [ne_comm]
  rw [hEq]
  exact h.2.2

/-- Reflexive-transitive closure of proper single-site edits on `[1, L]`. -/
inductive OneSiteReachable (L : ℕ) : (ℕ → Fin k) → (ℕ → Fin k) → Prop
  | refl {w : ℕ → Fin k} (hw : SchurColoring L w) : OneSiteReachable L w w
  | step {w₁ w₂ w₃ : ℕ → Fin k} :
      OneSiteStep L w₁ w₂ → OneSiteReachable L w₂ w₃ → OneSiteReachable L w₁ w₃

theorem OneSiteReachable.left_proper {L : ℕ} {w₁ w₂ : ℕ → Fin k}
    (h : OneSiteReachable L w₁ w₂) : SchurColoring L w₁ := by
  cases h with
  | refl hw => exact hw
  | step hs _ => exact hs.1

theorem OneSiteReachable.right_proper {L : ℕ} {w₁ w₂ : ℕ → Fin k}
    (h : OneSiteReachable L w₁ w₂) : SchurColoring L w₂ := by
  induction h with
  | refl hw => exact hw
  | step _ _ ih => exact ih

theorem OneSiteReachable.trans {L : ℕ} {w₁ w₂ w₃ : ℕ → Fin k}
    (h₁₂ : OneSiteReachable L w₁ w₂) (h₂₃ : OneSiteReachable L w₂ w₃) :
    OneSiteReachable L w₁ w₃ := by
  induction h₁₂ with
  | refl _ => exact h₂₃
  | step hs _ ih => exact .step hs (ih h₂₃)

theorem OneSiteReachable.symm {L : ℕ} {w₁ w₂ : ℕ → Fin k}
    (h : OneSiteReachable L w₁ w₂) : OneSiteReachable L w₂ w₁ := by
  induction h with
  | refl hw => exact .refl hw
  | step hs _ ih => exact ih.trans (.step hs.symm (.refl hs.1))

/-- **Single-step rigidity**: any `SelfSupporting L p` sub-assignment of `w₁` continues to agree
with `w₂` after a proper single-site edit on `[1, L]`. -/
theorem SelfSupporting.agrees_of_oneSiteStep {L : ℕ} {p : ℕ → Option (Fin k)}
    {w₁ w₂ : ℕ → Fin k}
    (hp : SelfSupporting L p) (hag : AgreesOnPartial L p w₁)
    (hstep : OneSiteStep L w₁ w₂) :
    AgreesOnPartial L p w₂ := by
  intro i hi col hpi
  have hw₁i : w₁ i = col := hag i hi col hpi
  by_contra hne2
  have hdiff_i : i ∈ (Icc 1 L).filter (fun x => w₂ x ≠ w₁ x) :=
    mem_filter.mpr ⟨hi, by rwa [hw₁i]⟩
  have hsame_other : ∀ j ∈ Icc 1 L, j ≠ i → w₂ j = w₁ j := by
    intro j hj hji
    by_contra hdiff_j
    have hj_mem : j ∈ (Icc 1 L).filter (fun x => w₂ x ≠ w₁ x) :=
      mem_filter.mpr ⟨hj, hdiff_j⟩
    exact hji (card_le_one.mp hstep.2.2 j hj_mem i hdiff_i)
  have hsub : SubPartial L (Function.update p i (some (w₂ i))) (fun z => some (w₂ z)) := by
    intro j hj c hjEq
    by_cases hji : j = i
    · subst j
      rwa [Function.update_self] at hjEq
    · rw [Function.update_of_ne hji] at hjEq
      have hw₁j : w₁ j = c := hag j hj c hjEq
      simp only [hsame_other j hj hji, hw₁j]
  have hp_w₂ : PartialSchurColoring L (fun z => some (w₂ z)) :=
    partialSchurColoring_some_iff.mpr hstep.2.1
  exact hp.2 i hi col hpi (w₂ i) hne2 (PartialSchurColoring.anti_subPartial hsub hp_w₂)

/-- **Walk invariance**: any `SelfSupporting L p` sub-assignment of `w₁` agrees with every `w₂`
reachable from `w₁` via proper single-site edits on `[1, L]`. -/
theorem SelfSupporting.agrees_of_oneSiteReachable {L : ℕ} {p : ℕ → Option (Fin k)}
    {w₁ w₂ : ℕ → Fin k}
    (hp : SelfSupporting L p) (hag : AgreesOnPartial L p w₁)
    (hreach : OneSiteReachable L w₁ w₂) :
    AgreesOnPartial L p w₂ := by
  induction hreach with
  | refl _ => exact hag
  | step hs _ ih => exact ih (hp.agrees_of_oneSiteStep hag hs)

end OneSiteWalks

/-! ### Unique greatest self-supporting core `pinnedCore` and iterative-peeling confluence -/

section PinnedCore

variable {k : ℕ}

open Classical in
/-- Greatest self-supporting partial colouring of `w` on `[1, L]` (normalized to `none` outside
`[1, L]`). -/
noncomputable def pinnedCore (L : ℕ) (w : ℕ → Fin k) (i : ℕ) : Option (Fin k) :=
  if i ∈ Icc 1 L ∧ ∃ p : ℕ → Option (Fin k),
      SelfSupporting L p ∧ AgreesOnPartial L p w ∧ p i = some (w i)
  then some (w i)
  else none

theorem pinnedCore_outside {L : ℕ} {w : ℕ → Fin k} {i : ℕ} (hi : i ∉ Icc 1 L) :
    pinnedCore L w i = none := by
  classical
  simp [pinnedCore, hi]

theorem pinnedCore_agrees (L : ℕ) (w : ℕ → Fin k) :
    AgreesOnPartial L (pinnedCore L w) w := by
  classical
  intro i _ col hEq
  unfold pinnedCore at hEq
  split_ifs at hEq
  exact Option.some.inj hEq

theorem subPartial_pinnedCore_of_selfSupporting {L : ℕ} {p : ℕ → Option (Fin k)}
    {w : ℕ → Fin k} (hp : SelfSupporting L p) (hag : AgreesOnPartial L p w) :
    SubPartial L p (pinnedCore L w) := by
  classical
  intro i hi col hpi
  have hwi : w i = col := hag i hi col hpi
  have hcond : i ∈ Icc 1 L ∧ ∃ q : ℕ → Option (Fin k),
      SelfSupporting L q ∧ AgreesOnPartial L q w ∧ q i = some (w i) :=
    ⟨hi, p, hp, hag, hwi ▸ hpi⟩
  unfold pinnedCore
  rw [ite_eq_left hcond, hwi]

/-- `pinnedCore L w` is itself `SelfSupporting L` whenever `w` is proper on `[1, L]`. -/
theorem pinnedCore_selfSupporting {L : ℕ} {w : ℕ → Fin k} (hw : SchurColoring L w) :
    SelfSupporting L (pinnedCore L w) := by
  classical
  have hpartial : PartialSchurColoring L (pinnedCore L w) :=
    PartialSchurColoring.anti_subPartial
      (agreesOnPartial_iff_subPartial_some.mp (pinnedCore_agrees L w))
      (partialSchurColoring_some_iff.mpr hw)
  refine ⟨hpartial, ?_⟩
  intro i hi col hcore d hdne hupd
  have hcore' := hcore
  unfold pinnedCore at hcore'
  split_ifs at hcore' with hcond
  have hwi : w i = col := Option.some.inj hcore'
  obtain ⟨_, p, hp, hag, hpi⟩ := hcond
  have hsub := subPartial_pinnedCore_of_selfSupporting hp hag
  have hsub_upd := subPartial_update_some hsub i d
  exact hp.2 i hi (w i) hpi d (hwi ▸ hdne)
    (PartialSchurColoring.anti_subPartial hsub_upd hupd)

/-- **Exact walk invariance of `pinnedCore`**: any two words connected by proper single-site edits
on `[1, L]` have identical `pinnedCore`. -/
theorem pinnedCore_eq_of_oneSiteReachable {L : ℕ} {w₁ w₂ : ℕ → Fin k}
    (hreach : OneSiteReachable L w₁ w₂) :
    pinnedCore L w₁ = pinnedCore L w₂ := by
  have h12 : SubPartial L (pinnedCore L w₁) (pinnedCore L w₂) := by
    have hss := pinnedCore_selfSupporting hreach.left_proper
    have hag2 := hss.agrees_of_oneSiteReachable (pinnedCore_agrees L w₁) hreach
    exact subPartial_pinnedCore_of_selfSupporting hss hag2
  have h21 : SubPartial L (pinnedCore L w₂) (pinnedCore L w₁) := by
    have hss := pinnedCore_selfSupporting hreach.right_proper
    have hag1 := hss.agrees_of_oneSiteReachable (pinnedCore_agrees L w₂) hreach.symm
    exact subPartial_pinnedCore_of_selfSupporting hss hag1
  funext i
  by_cases hi : i ∈ Icc 1 L
  · cases h₁ : pinnedCore L w₁ i with
    | none =>
        cases h₂ : pinnedCore L w₂ i with
        | none => rfl
        | some c =>
            have := h21 i hi c h₂
            rw [h₁] at this
            cases this
    | some c =>
        exact (h12 i hi c h₁).symm
  · rw [pinnedCore_outside hi, pinnedCore_outside hi]

/-- **Single peeling-deletion soundness**: if `SubPartial L (pinnedCore L w) p` and site
`i ∈ [1, L]` (`p i = some col`) admits a proper alternative colour `d ≠ col` in `p`, then
`pinnedCore L w i = none` and unpinning `i` (`Function.update p i none`) preserves
`SubPartial L (pinnedCore L w)`. -/
theorem peelStep_preserves_pinnedCore {L : ℕ} {w : ℕ → Fin k} {p : ℕ → Option (Fin k)}
    {i : ℕ} {col d : Fin k}
    (hw : SchurColoring L w)
    (hsub : SubPartial L (pinnedCore L w) p)
    (hi : i ∈ Icc 1 L) (hpi : p i = some col) (hdne : d ≠ col)
    (hlegal : PartialSchurColoring L (Function.update p i (some d))) :
    pinnedCore L w i = none ∧ SubPartial L (pinnedCore L w) (Function.update p i none) := by
  have hnone : pinnedCore L w i = none := by
    cases hci : pinnedCore L w i with
    | none => rfl
    | some c' =>
        have hEq : some c' = some col := (hsub i hi c' hci).symm.trans hpi
        injection hEq with hc'
        subst hc'
        have hsub_upd := subPartial_update_some hsub i d
        exact ((pinnedCore_selfSupporting hw).2 i hi c' hci d hdne
          (PartialSchurColoring.anti_subPartial hsub_upd hlegal)).elim
  refine ⟨hnone, ?_⟩
  intro j hj c hjcore
  by_cases hji : j = i
  · subst j
    rw [hnone] at hjcore
    cases hjcore
  · rw [Function.update_of_ne hji]
    exact hsub j hj c hjcore

/-- **Confluence of iterative peeling**: any terminal `SelfSupporting L p` fixed point reached from
`w` (agreeing with `w` on `[1, L]`, `none` outside `[1, L]`, and retaining `SubPartial L (pinnedCore L w) p`)
equals `pinnedCore L w`. -/
theorem peel_fixedPoint_eq_pinnedCore {L : ℕ} {w : ℕ → Fin k} {p : ℕ → Option (Fin k)}
    (hout : ∀ i, i ∉ Icc 1 L → p i = none)
    (hag : AgreesOnPartial L p w)
    (hsub_core : SubPartial L (pinnedCore L w) p)
    (hss : SelfSupporting L p) :
    p = pinnedCore L w := by
  have hsub_p := subPartial_pinnedCore_of_selfSupporting hss hag
  funext i
  by_cases hi : i ∈ Icc 1 L
  · cases hpi : p i with
    | none =>
        cases hci : pinnedCore L w i with
        | none => rfl
        | some c =>
            have := hsub_core i hi c hci
            rw [hpi] at this
            cases this
    | some c =>
        exact (hsub_p i hi c hpi).symm
  · rw [hout i hi, pinnedCore_outside hi]

end PinnedCore

/-! ### Prefix monotonicity and window mirror-disagreement prefix separation -/

section PrefixSeparation

variable {k : ℕ}

/-- A `SelfSupporting L` partial colouring that is `none` outside `[1, L]` remains
`SelfSupporting N` at every longer horizon `N ≥ L`. -/
theorem SelfSupporting.extend_horizon {L N : ℕ} {p : ℕ → Option (Fin k)}
    (hLN : L ≤ N) (hout : ∀ i, i ∉ Icc 1 L → p i = none)
    (hp : SelfSupporting L p) :
    SelfSupporting N p := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy _ col hpx hpy hpz
    by_cases hxyL : x + y ≤ L
    · exact hp.1 x y hx hy hxyL col hpx hpy hpz
    · have hnot : x + y ∉ Icc 1 L := by simp [mem_Icc]; omega
      rw [hout (x + y) hnot] at hpz
      cases hpz
  · intro i _ col hpi d hdne hupdN
    have hiL : i ∈ Icc 1 L := by
      by_contra hnot
      rw [hout i hnot] at hpi
      cases hpi
    exact hp.2 i hiL col hpi d hdne (PartialSchurColoring.mono_len hLN hupdN)

/-- **Prefix monotonicity of `pinnedCore`**: if `L ≤ N`, `SchurColoring N u`, and `u`'s prefix on
`[1, L]` is single-site-edit reachable from `w`, then `pinnedCore L w` is a sub-assignment of
`pinnedCore N u`. -/
theorem pinnedCore_prefix_subPartial {L N : ℕ} {w u : ℕ → Fin k}
    (hLN : L ≤ N) (_hu : SchurColoring N u) (hreach : OneSiteReachable L w u) :
    SubPartial N (pinnedCore L w) (pinnedCore N u) := by
  have hssL : SelfSupporting L (pinnedCore L w) :=
    pinnedCore_selfSupporting hreach.left_proper
  have hagL : AgreesOnPartial L (pinnedCore L w) u :=
    hssL.agrees_of_oneSiteReachable (pinnedCore_agrees L w) hreach
  have hssN : SelfSupporting N (pinnedCore L w) :=
    hssL.extend_horizon hLN (fun _ hi => pinnedCore_outside hi)
  have hagN : AgreesOnPartial N (pinnedCore L w) u := by
    intro i _ col hci
    by_cases hiL : i ∈ Icc 1 L
    · exact hagL i hiL col hci
    · rw [pinnedCore_outside hiL] at hci
      cases hci
  exact subPartial_pinnedCore_of_selfSupporting hssN hagN

/-- Number of unordered mirror pairs `(i, m - i)` (`1 ≤ i`, `2 * i < m`, `m - i ≤ L`) that are both
pinned in `p` and carry distinct colours (matching `s7_peel_frontier.py`). -/
def pinnedMirrorDisagreements (L : ℕ) (p : ℕ → Option (Fin k)) (m : ℕ) : ℕ :=
  ((Icc 1 ((m - 1) / 2)).filter fun i =>
    m - i ≤ L ∧ ∃ c₁ c₂ : Fin k, p i = some c₁ ∧ p (m - i) = some c₂ ∧ c₁ ≠ c₂).card

theorem pinnedMirrorDisagreements_mono {L N : ℕ} {p q : ℕ → Option (Fin k)}
    (hLN : L ≤ N) (hsub : SubPartial L p q) (m : ℕ) :
    pinnedMirrorDisagreements L p m ≤ pinnedMirrorDisagreements N q m := by
  unfold pinnedMirrorDisagreements
  apply card_le_card
  intro i hi
  obtain ⟨hiI, hmiL, c₁, c₂, hpi, hpmi, hne⟩ := mem_filter.mp hi
  obtain ⟨hi1, hi2⟩ := mem_Icc.mp hiI
  have hi_memL : i ∈ Icc 1 L := mem_Icc.mpr ⟨hi1, by omega⟩
  have hmi_memL : m - i ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, hmiL⟩
  exact mem_filter.mpr ⟨hiI, hmiL.trans hLN, c₁, c₂,
    hsub i hi_memL c₁ hpi, hsub (m - i) hmi_memL c₂ hpmi, hne⟩

/-- Minimum pinned mirror disagreements of `p` across a nonempty finite window `W` of reflection
axes (for `s7_peel_frontier.py` at target length `N`, `W = Icc (N + 1 - N / 4) (N + 1 + N / 4)`). -/
def windowForcedDisagreements (L : ℕ) (p : ℕ → Option (Fin k))
    (W : Finset ℕ) (hW : W.Nonempty) : ℕ :=
  (W.image (pinnedMirrorDisagreements L p)).min' (hW.image _)

theorem windowForcedDisagreements_mono {L N : ℕ} {p q : ℕ → Option (Fin k)}
    (hLN : L ≤ N) (hsub : SubPartial L p q) (W : Finset ℕ) (hW : W.Nonempty) :
    windowForcedDisagreements L p W hW ≤ windowForcedDisagreements N q W hW := by
  unfold windowForcedDisagreements
  apply le_min'
  intro val hval
  obtain ⟨m, hmW, rfl⟩ := mem_image.mp hval
  exact (min'_le _ _ (mem_image_of_mem _ hmW)).trans
    (pinnedMirrorDisagreements_mono hLN hsub m)

/-- Monotonicity of `windowForcedDisagreements` from a length-`L` candidate `w` to any proper
length-`N` word `u` (`L ≤ N`) whose length-`L` prefix is single-site-edit reachable from `w`. -/
theorem windowForcedDisagreements_pinnedCore_le_of_oneSiteReachable
    {L N : ℕ} {w u : ℕ → Fin k}
    (hLN : L ≤ N) (hu : SchurColoring N u) (hreach : OneSiteReachable L w u)
    (W : Finset ℕ) (hW : W.Nonempty) :
    windowForcedDisagreements L (pinnedCore L w) W hW ≤
      windowForcedDisagreements N (pinnedCore N u) W hW := by
  have hsubN := pinnedCore_prefix_subPartial hLN hu hreach
  have hsubL : SubPartial L (pinnedCore L w) (pinnedCore N u) :=
    fun i hi => hsubN i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans hLN⟩)
  exact windowForcedDisagreements_mono hLN hsubL W hW

/-- **Window mirror-disagreement prefix separation (`B_k(F)` breakthrough criterion)**:
if `L ≤ N`, `SchurColoring N u`, and `u` has strictly fewer forced mirror disagreements across `W`
than `w` (`min_{m ∈ W} F_m(u) < min_{m ∈ W} F_m(w)`), then `u`'s length-`L` prefix is **not**
reachable from `w` by any sequence of proper single-site edits on `[1, L]`. -/
theorem not_oneSiteReachable_prefix_of_windowForcedDisagreements_lt
    {L N : ℕ} {w u : ℕ → Fin k}
    (hLN : L ≤ N) (hu : SchurColoring N u)
    (W : Finset ℕ) (hW : W.Nonempty)
    (hlt : windowForcedDisagreements N (pinnedCore N u) W hW <
      windowForcedDisagreements L (pinnedCore L w) W hW) :
    ¬ OneSiteReachable L w u := by
  intro hreach
  have hle := windowForcedDisagreements_pinnedCore_le_of_oneSiteReachable hLN hu hreach W hW
  omega

end PrefixSeparation

end ClassicalSchur
