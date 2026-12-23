import ClassicalSchur.Midpoint

/-!
Soundness of finite-domain certificates for extensions of a fixed base.
A certificate is a derivation whose local rules are checked against its current
domains. `round` reads one common pre-round domain state.
-/

namespace ClassicalSchur.DomainCertificate

open Finset

variable {k N n : ℕ}

/-- A colouring extends the recorded base on the positive sites through `n`. -/
def Extends (base colour : ℕ → Fin k) (n : ℕ) : Prop :=
  ∀ x, 0 < x → x ≤ n → colour x = base x

/-- Every future site's true colour is present in its current domain. -/
def Fits (domains : ℕ → Finset (Fin k)) (colour : ℕ → Fin k) (n N : ℕ) : Prop :=
  ∀ z, n < z → z ≤ N → colour z ∈ domains z

/-- Prefix-pair exclusions at a future site. -/
def initialDomain (base : ℕ → Fin k) (n z : ℕ) : Finset (Fin k) :=
  univ.filter fun c => ∀ x : Fin (n + 1),
    0 < x.val → 0 < z - x.val → z - x.val ≤ n → x.val ≤ z →
      base x.val = c → base (z - x.val) ≠ c

/-- Initialization retains every colour realised by a proper extension. -/
theorem initial_fits (base colour : ℕ → Fin k) (hc : SchurColoring N colour)
    (he : Extends base colour n) : Fits (initialDomain base n) colour n N := by
  intro z hnz hzN
  simp only [initialDomain, mem_filter, mem_univ, true_and]
  intro x hx hy hyn hxz hpx hpy
  have hxn : x.val ≤ n := by omega
  have hcx : colour x.val = colour z := (he x.val hx hxn).trans hpx
  have hcy : colour (z - x.val) = colour z := (he _ hy hyn).trans hpy
  have hsum : x.val + (z - x.val) = z := by omega
  have h := hc x.val (z - x.val) hx hy (by omega) (hcx.trans hcy.symm)
  exact h (by rw [hsum, hcx])

/-- A pair and its positive difference cannot all have the same colour. -/
theorem colour_ne_of_difference (colour : ℕ → Fin k) (hc : SchurColoring N colour)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hiN : i ≤ N) (hjN : j ≤ N)
    (hne : i ≠ j) (hij : colour i = colour j) : colour (Nat.dist i j) ≠ colour i := by
  intro hdiff
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd : Nat.dist i j + i = j := by simp [Nat.dist_eq_sub_of_le (le_of_lt hlt)]; omega
    have hp : 0 < Nat.dist i j := by simp [Nat.dist_eq_sub_of_le (le_of_lt hlt)]; omega
    have h := hc (Nat.dist i j) i hp hi (by omega) hdiff
    apply h
    rw [hd]
    exact hij.symm.trans hdiff.symm
  · have hd : Nat.dist i j + j = i := by rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (le_of_lt hgt)]; omega
    have hp : 0 < Nat.dist i j := Nat.dist_pos_of_ne hne
    have h := hc (Nat.dist i j) j hp hj (by omega) (hdiff.trans hij)
    apply h
    rw [hd]
    exact hdiff.symm

/-- A singleton at `i` excludes its colour at `j` when the fixed difference has
that colour. Both sites are in the active future window. -/
theorem delete_fits (base colour : ℕ → Fin k) (domains : ℕ → Finset (Fin k))
    (hc : SchurColoring N colour) (he : Extends base colour n)
    (hf : Fits domains colour n N) {i j : ℕ} {a : Fin k}
    (hin : n < i) (hiN : i ≤ N) (hjn : n < j) (hjN : j ≤ N)
    (hne : i ≠ j) (hdn : Nat.dist i j ≤ n)
    (hfix : base (Nat.dist i j) = a) (hsingle : domains i = {a}) :
    Fits (Function.update domains j (domains j \ {a})) colour n N := by
  have hiColour : colour i = a := by simpa [hsingle] using hf i hin hiN
  have hdpos : 0 < Nat.dist i j := Nat.dist_pos_of_ne hne
  have hdColour : colour (Nat.dist i j) = a := (he _ hdpos hdn).trans hfix
  have hjColour : colour j ≠ a := by
    intro hjEq
    apply colour_ne_of_difference colour hc (by omega) (by omega) hiN hjN hne
      (hiColour.trans hjEq.symm)
    exact hdColour.trans hiColour.symm
  intro z hnz hzN
  by_cases hzj : z = j
  · subst z
    simp only [Function.update_self, mem_sdiff, mem_singleton]
    exact ⟨hf j hjn hjN, hjColour⟩
  · simp only [Function.update_of_ne hzj]
    exact hf z hnz hzN

/-- Every deleted entry in a synchronous round has a singleton witness in the
same pre-round state. -/
def ValidRound (base : ℕ → Fin k) (domains removed : ℕ → Finset (Fin k))
    (n N : ℕ) : Prop :=
  ∀ j, n < j → j ≤ N → ∀ a ∈ removed j,
    ∃ i, n < i ∧ i ≤ N ∧ i ≠ j ∧ Nat.dist i j ≤ n ∧
      base (Nat.dist i j) = a ∧ domains i = {a}

/-- Simultaneous deletions are sound when all witnesses refer to the pre-round
snapshot. -/
theorem round_fits (base colour : ℕ → Fin k) (domains removed : ℕ → Finset (Fin k))
    (hc : SchurColoring N colour) (he : Extends base colour n)
    (hf : Fits domains colour n N) (hr : ValidRound base domains removed n N) :
    Fits (fun z => domains z \ removed z) colour n N := by
  intro j hjn hjN
  apply mem_sdiff.mpr
  refine ⟨hf j hjn hjN, ?_⟩
  intro hrem
  obtain ⟨i, hin, hiN, hne, hdn, hfix, hsingle⟩ := hr j hjn hjN (colour j) hrem
  have h := delete_fits base colour domains hc he hf hin hiN hjn hjN hne hdn hfix hsingle
  have hj := h j hjn hjN
  simp at hj

/-- A certificate is built from an empty domain, a justified sequential delete,
a validated synchronous round, or exhaustive branching over a domain. -/
inductive Refutation (base : ℕ → Fin k) (n N : ℕ) : (ℕ → Finset (Fin k)) → Prop
  | empty {domains} (z : ℕ) (hz : n < z) (hzN : z ≤ N) (he : domains z = ∅) :
      Refutation base n N domains
  | delete {domains} (i j : ℕ) (a : Fin k) (hi : n < i) (hiN : i ≤ N)
      (hj : n < j) (hjN : j ≤ N) (hne : i ≠ j) (hdn : Nat.dist i j ≤ n)
      (hfix : base (Nat.dist i j) = a) (hsingle : domains i = {a})
      (next : Refutation base n N (Function.update domains j (domains j \ {a}))) :
      Refutation base n N domains
  | round {domains} (removed : ℕ → Finset (Fin k))
      (valid : ValidRound base domains removed n N)
      (next : Refutation base n N (fun z => domains z \ removed z)) :
      Refutation base n N domains
  | split {domains} (i : ℕ) (hi : n < i) (hiN : i ≤ N)
      (branches : ∀ a ∈ domains i, Refutation base n N (Function.update domains i {a})) :
      Refutation base n N domains

/-- A sound certificate excludes every proper extension that fits the starting
domains. In a split, the purported extension follows its actual colour branch. -/
theorem refutation_sound (base colour : ℕ → Fin k) (hc : SchurColoring N colour)
    (he : Extends base colour n) {domains : ℕ → Finset (Fin k)}
    (proof : Refutation base n N domains) : ¬ Fits domains colour n N := by
  induction proof with
  | empty z hz hzN hempty =>
      intro hf
      have := hf z hz hzN
      simp [hempty] at this
  | delete i j a hi hiN hj hjN hne hdn hfix hsingle next ih =>
      intro hf
      exact ih (delete_fits base colour _ hc he hf hi hiN hj hjN hne hdn hfix hsingle)
  | round removed valid next ih =>
      intro hf
      exact ih (round_fits base colour _ removed hc he hf valid)
  | split i hi hiN branches ih =>
      intro hf
      have hci := hf i hi hiN
      apply ih (colour i) hci
      intro z hnz hzN
      by_cases hzi : z = i
      · subst z
        simp
      · simp only [Function.update_of_ne hzi]
        exact hf z hnz hzN

/-- A certificate starting from base-pair initialization precludes any proper
extension through the active end. -/
theorem no_extension_of_refutation (base : ℕ → Fin k)
    (proof : Refutation base n N (initialDomain base n)) :
    ¬ ∃ colour, SchurColoring N colour ∧ Extends base colour n := by
  rintro ⟨colour, hc, he⟩
  exact refutation_sound base colour hc he proof (initial_fits base colour hc he)

end ClassicalSchur.DomainCertificate

namespace ClassicalSchur.DomainCertificate

/-- An executable finite tree for empty domains, sequential deletions, and
binary splits. A multi-colour fork can be expanded into binary splits. -/
inductive Trace (k : ℕ) where
  | empty (z : ℕ)
  | delete (i j : ℕ) (a : Fin k) (next : Trace k)
  | split (i : ℕ) (a : Fin k) (yes no : Trace k)
  deriving Repr

/-- Check every step against the current domains. Split branches cover the
chosen colour and every other colour, regardless of whether the chosen colour
occurs in the current domain. -/
def Trace.check {k : ℕ} (base : ℕ → Fin k) (n N : ℕ) :
    Trace k → (ℕ → Finset (Fin k)) → Bool
  | .empty z, domains => decide (n < z ∧ z ≤ N ∧ domains z = ∅)
  | .delete i j a next, domains =>
      decide (n < i ∧ i ≤ N ∧ n < j ∧ j ≤ N ∧ i ≠ j ∧
        Nat.dist i j ≤ n ∧ base (Nat.dist i j) = a ∧ domains i = {a}) &&
      next.check base n N (Function.update domains j (domains j \ {a}))
  | .split i a yes no, domains =>
      decide (n < i ∧ i ≤ N) &&
      yes.check base n N (Function.update domains i {a}) &&
      no.check base n N (Function.update domains i (domains i \ {a}))

/-- Acceptance by the executable checker excludes every fitting proper
extension. The checker validates all indices, fixed difference colours and
singleton domains rather than trusting the producer of the trace. -/
theorem Trace.check_sound {k n N : ℕ} (base colour : ℕ → Fin k)
    (hc : SchurColoring N colour) (he : Extends base colour n)
    (trace : Trace k) (domains : ℕ → Finset (Fin k))
    (hcheck : trace.check base n N domains = true) : ¬ Fits domains colour n N := by
  induction trace generalizing domains with
  | empty z =>
      simp only [Trace.check, decide_eq_true_eq] at hcheck
      intro hf
      obtain ⟨hz, hzN, hempty⟩ := hcheck
      have hm := hf z hz hzN
      simp [hempty] at hm
  | delete i j a next ih =>
      simp only [Trace.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨hi, hiN, hj, hjN, hne, hdn, hfix, hsingle⟩, hn⟩ := hcheck
      intro hf
      exact ih _ hn (delete_fits base colour domains hc he hf hi hiN hj hjN hne hdn hfix hsingle)
  | split i a yes no ihYes ihNo =>
      simp only [Trace.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      obtain ⟨⟨⟨hi, hiN⟩, hy⟩, hn⟩ := hcheck
      intro hf
      by_cases hcEq : colour i = a
      · apply ihYes _ hy
        intro z hnz hzN
        by_cases hz : z = i
        · subst z
          simp [hcEq]
        · simp only [Function.update_of_ne hz]
          exact hf z hnz hzN
      · apply ihNo _ hn
        intro z hnz hzN
        by_cases hz : z = i
        · subst z
          simp only [Function.update_self, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨hf i hi hiN, hcEq⟩
        · simp only [Function.update_of_ne hz]
          exact hf z hnz hzN

end ClassicalSchur.DomainCertificate

namespace ClassicalSchur.DomainCertificate

/-- Acceptance from domains initialized by fixed-prefix pairs excludes every
proper extension through the requested active end. -/
theorem Trace.no_extension {k n N : ℕ} (base : ℕ → Fin k) (trace : Trace k)
    (hcheck : trace.check base n N (initialDomain base n) = true) :
    ¬ ∃ colour, SchurColoring N colour ∧ Extends base colour n := by
  rintro ⟨colour, hc, he⟩
  exact trace.check_sound base colour hc he _ hcheck (initial_fits base colour hc he)

end ClassicalSchur.DomainCertificate
