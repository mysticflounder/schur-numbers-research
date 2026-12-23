import ClassicalSchur.Midpoint

/-! Safe recolourings of upper-half sites, based on coloring-model/future-blockers.md. -/
namespace ClassicalSchur.UpperSwitch

/-- `v` avoids every old-prefix pair summing to the hole `n`. -/
def PrefixLegal {k : ℕ} (c : ℕ → Fin k) (n : ℕ) (v : Fin k) : Prop :=
  ∀ a b, 0 < a → 0 < b → a + b = n → c a = v → c b ≠ v

/-- Every old-prefix occurrence of `v` that could interact with `n` has
an old-prefix witness forbidding `v` at the resulting future site. -/
def NoFutureBlockers {k : ℕ} (c : ℕ → Fin k) (N n : ℕ) (v : Fin k) : Prop :=
  ∀ x, 0 < x → x < n → n + x ≤ N → c x = v →
    ∃ a b, 0 < a ∧ 0 < b ∧ a < n ∧ b < n ∧ a + b = n + x ∧ c a = v ∧ c b = v

/-- A single switch is safe after any already-proper suffix changes, provided
that sites below the switch retain their original colors. -/
theorem safe_upper_switch {k N n : ℕ} {base current : ℕ → Fin k} {v : Fin k}
    (hupper : N < 2 * n)
    (hproper : SchurColoring N current)
    (hprefix : ∀ x, x < n → current x = base x)
    (hlegal : PrefixLegal base n v)
    (hblock : NoFutureBlockers base N n v) :
    SchurColoring N (Function.update current n v) := by
  classical
  intro x y hx hy hxy hcolors hsum
  by_cases hxn : x = n
  · subst x
    have hyn : y < n := by omega
    have hyc : base y = v := by
      simpa [Function.update, hyn.ne, hprefix y hyn] using hcolors.symm
    obtain ⟨a,b,ha,hb,han,hbn,hs,ca,cb⟩ := hblock y hy hyn hxy hyc
    have hsumcur : current (n+y) = v := by
      have hne : n+y ≠ n := by omega
      simpa [Function.update, hne, Nat.ne_of_gt hy] using hsum
    have hcabc : current a = current b := by rw [hprefix a han, hprefix b hbn, ca, cb]
    have hbad := hproper a b ha hb (by omega) hcabc
    apply hbad
    rw [hprefix a han, ca, hs]
    exact hsumcur
  · by_cases hyn : y = n
    · subst y
      have hxn' : x < n := by omega
      have hxc : base x = v := by
        simpa [Function.update, hxn, hprefix x hxn'] using hcolors
      obtain ⟨a,b,ha,hb,han,hbn,hs,ca,cb⟩ := hblock x hx hxn' (by omega) hxc
      have hsumcur : current (n+x) = v := by
        have hne : x+n ≠ n := by omega
        simpa [Function.update, hxn, hprefix x hxn', hxc, hne, Nat.ne_of_gt hx, Nat.add_comm] using hsum
      have hcabc : current a = current b := by rw [hprefix a han, hprefix b hbn, ca, cb]
      have hbad := hproper a b ha hb (by omega) hcabc
      apply hbad
      rw [hprefix a han, ca, hs]
      exact hsumcur
    · by_cases hzn : x+y=n
      · have hxl : x<n := by omega
        have hyl : y<n := by omega
        have hcx : base x = v := by
          simpa [Function.update, hxn, hprefix x hxl, hzn] using hsum.symm
        have hcy : base y = v := by
          have hc : current y = current x := by simpa [Function.update, hxn, hyn] using hcolors.symm
          rw [hprefix y hyl, hprefix x hxl, hcx] at hc
          exact hc
        exact hlegal x y hx hy hzn hcx hcy
      · have heq : current x = current y := by simpa [Function.update, hxn, hyn] using hcolors
        have hend : current (x+y) = current x := by
          simpa [Function.update, hxn, hzn] using hsum
        exact hproper x y hx hy hxy heq hend

end ClassicalSchur.UpperSwitch

namespace ClassicalSchur.UpperSwitch

/-- Apply the tail first, so that an increasing list is recoloured in
decreasing site order. -/
def applySwitches {k : ℕ} (base choice : ℕ → Fin k) : List ℕ → ℕ → Fin k
  | [] => base
  | n :: rest => Function.update (applySwitches base choice rest) n (choice n)

/-- Sites before all of the switches retain the original colour. -/
theorem applySwitches_before {k : ℕ} (base choice : ℕ → Fin k) (sites : List ℕ)
    {x : ℕ} (hbefore : ∀ n ∈ sites, x < n) :
    applySwitches base choice sites x = base x := by
  induction sites with
  | nil => rfl
  | cons n rest ih =>
    have hxn : x ≠ n := by
      have := hbefore n (by simp)
      omega
    simp only [applySwitches, Function.update_of_ne hxn]
    apply ih
    intro y hy
    exact hbefore y (by simp [hy])

/-- Independently chosen safe upper-half colours remain proper when all are
applied in decreasing order. The original colour may always be left unchanged
by omitting a site from the list. -/
theorem independent_upper_switches {k N : ℕ} (base choice : ℕ → Fin k)
    (hbase : SchurColoring N base) (sites : List ℕ)
    (hsorted : sites.Pairwise (· < ·))
    (hupper : ∀ n ∈ sites, 0 < n ∧ n ≤ N ∧ N < 2 * n)
    (hsafe : ∀ n ∈ sites, choice n = base n ∨
      (PrefixLegal base n (choice n) ∧ NoFutureBlockers base N n (choice n))) :
    SchurColoring N (applySwitches base choice sites) := by
  induction sites with
  | nil => simpa [applySwitches] using hbase
  | cons n rest ih =>
    have hsorted' := List.pairwise_cons.mp hsorted
    have hrest : SchurColoring N (applySwitches base choice rest) :=
      ih hsorted'.2 (fun x hx => hupper x (by simp [hx]))
        (fun x hx => hsafe x (by simp [hx]))
    have hn := hupper n (by simp)
    have hs := hsafe n (by simp)
    have hp : ∀ x, x < n → applySwitches base choice rest x = base x := by
      intro x hx
      apply applySwitches_before
      intro y hy
      have := hsorted'.1 y hy
      omega
    rcases hs with heq | ⟨hl, hb⟩
    · have hunchanged : applySwitches base choice rest n = base n := by
        apply applySwitches_before
        exact hsorted'.1
      simpa only [applySwitches, heq, ← hunchanged, Function.update_eq_self] using hrest
    · simpa only [applySwitches] using safe_upper_switch hn.2.2 hrest hp hl hb

end ClassicalSchur.UpperSwitch

namespace ClassicalSchur.UpperSwitch

/-- Every selected site receives its own selected color. -/
theorem applySwitches_at {k : ℕ} (base choice : ℕ → Fin k) (sites : List ℕ)
    (hsorted : sites.Pairwise (· < ·)) {x : ℕ} (hx : x ∈ sites) :
    applySwitches base choice sites x = choice x := by
  induction sites with
  | nil => simp at hx
  | cons n rest ih =>
    have hsorted' := List.pairwise_cons.mp hsorted
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [applySwitches]
    · have hne : x ≠ n := by
        have := hsorted'.1 x hx
        omega
      simp only [applySwitches, Function.update_of_ne hne]
      exact ih hsorted'.2 hx

/-- If the unchanged first half contains every color, any renaming taking one
switched word to another fixes every color. -/
theorem renaming_fixed_by_unchanged_half {k N : ℕ} (base left right : ℕ → Fin k)
    (rename : Equiv.Perm (Fin k))
    (hleft : ∀ x, 0 < x → 2*x ≤ N → left x = base x)
    (hright : ∀ x, 0 < x → 2*x ≤ N → right x = base x)
    (hall : ∀ c, ∃ x, 0 < x ∧ 2*x ≤ N ∧ base x = c)
    (hren : ∀ x, 0 < x → x ≤ N → left x = rename (right x)) :
    ∀ c, rename c = c := by
  intro c
  obtain ⟨x, hx, hhalf, hc⟩ := hall c
  have he := hren x hx (by omega)
  rw [hleft x hx hhalf, hright x hx hhalf, hc] at he
  exact he.symm

/-- When the first half uses all colors, a global color renaming between two
independently switched words forces the same choice at every switched site. -/
theorem choices_eq_of_renaming {k N : ℕ} (base leftChoice rightChoice : ℕ → Fin k)
    (sites : List ℕ) (hsorted : sites.Pairwise (· < ·))
    (hupper : ∀ n ∈ sites, 0 < n ∧ n ≤ N ∧ N < 2*n)
    (hall : ∀ c, ∃ x, 0 < x ∧ 2*x ≤ N ∧ base x = c)
    (rename : Equiv.Perm (Fin k))
    (hren : ∀ x, 0 < x → x ≤ N →
      applySwitches base leftChoice sites x = rename (applySwitches base rightChoice sites x)) :
    ∀ n ∈ sites, leftChoice n = rightChoice n := by
  have hfirst : ∀ (choice : ℕ → Fin k) x, 0 < x → 2*x ≤ N →
      applySwitches base choice sites x = base x := by
    intro choice x hx hxhalf
    apply applySwitches_before
    intro n hn
    have h := hupper n hn
    omega
  have hfix : ∀ c, rename c = c :=
    renaming_fixed_by_unchanged_half base _ _ rename (hfirst leftChoice) (hfirst rightChoice) hall hren
  intro n hn
  have bounds := hupper n hn
  have h := hren n bounds.1 bounds.2.1
  rw [applySwitches_at base leftChoice sites hsorted hn,
      applySwitches_at base rightChoice sites hsorted hn, hfix] at h
  exact h

end ClassicalSchur.UpperSwitch

namespace ClassicalSchur.UpperSwitch

/-- The finite collection of independent choices has the product cardinality,
including an empty product or an empty option set. -/
theorem choice_product_card {k : ℕ} (sites : Finset ℕ) (options : ℕ → Finset (Fin k)) :
    Fintype.card ((i : {n // n ∈ sites}) → {c // c ∈ options i.1}) =
      ∏ i ∈ sites, (options i).card := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]
  simpa using Finset.prod_attach sites (fun i => (options i).card)

end ClassicalSchur.UpperSwitch

namespace ClassicalSchur.UpperSwitch

/-- A selection of one listed color at each switch site. -/
abbrev SiteChoices {k : ℕ} (sites : List ℕ) (options : ℕ → Finset (Fin k)) :=
  (i : {n // n ∈ sites.toFinset}) → {c // c ∈ options i.1}

/-- Extend a finite choice to a coloring, leaving all unselected sites alone. -/
noncomputable def choiceColor {k : ℕ} (base : ℕ → Fin k) (sites : List ℕ)
    (options : ℕ → Finset (Fin k)) (choices : SiteChoices sites options) (x : ℕ) : Fin k := by
  classical
  exact if hx : x ∈ sites.toFinset then (choices ⟨x, hx⟩).1 else base x

/-- The finite word resulting from a choice. -/
noncomputable def switchedWord {k N : ℕ} (base : ℕ → Fin k) (sites : List ℕ)
    (options : ℕ → Finset (Fin k)) (choices : SiteChoices sites options) : Fin (N+1) → Fin k :=
  fun x => applySwitches base (choiceColor base sites options choices) sites x

/-- Distinct independent choices give distinct finite words. -/
theorem switchedWord_injective {k N : ℕ} (base : ℕ → Fin k) (sites : List ℕ)
    (options : ℕ → Finset (Fin k)) (hsorted : sites.Pairwise (· < ·))
    (hwithin : ∀ n ∈ sites, n ≤ N) :
    Function.Injective (switchedWord (N := N) base sites options) := by
  classical
  intro left right heq
  funext x
  apply Subtype.ext
  have hx : x.1 ∈ sites := List.mem_toFinset.mp x.2
  have hbound := hwithin x.1 hx
  have hpoint := congrFun heq (⟨x.1, by omega⟩ : Fin (N+1))
  simp only [switchedWord, applySwitches_at base _ sites hsorted hx, choiceColor, x.2,
    dite_true] at hpoint
  exact hpoint

/-- The number of generated finite words is the product of the option counts. -/
theorem switchedWord_count {k N : ℕ} (base : ℕ → Fin k) (sites : List ℕ)
    (options : ℕ → Finset (Fin k)) (hsorted : sites.Pairwise (· < ·))
    (hwithin : ∀ n ∈ sites, n ≤ N) :
    (Finset.univ.image (switchedWord (N := N) base sites options)).card =
      ∏ i ∈ sites.toFinset, (options i).card := by
  classical
  rw [Finset.card_image_of_injective _ (switchedWord_injective base sites options hsorted hwithin)]
  simp only [Finset.card_univ]
  exact choice_product_card sites.toFinset options

end ClassicalSchur.UpperSwitch

namespace ClassicalSchur.UpperSwitch

/-- Two finite positive-site words are identified by a global color renaming. -/
def wordColorSetoid (k N : ℕ) : Setoid (Fin (N+1) → Fin k) where
  r f g := ∃ σ : Equiv.Perm (Fin k), ∀ x, 0 < x.1 → f x = σ (g x)
  iseqv := by
    constructor
    · intro f
      exact ⟨Equiv.refl _, by simp⟩
    · intro f g ⟨σ, hσ⟩
      refine ⟨σ.symm, ?_⟩
      intro x hx
      have h := hσ x hx
      simpa using congrArg σ.symm h.symm
    · intro f g h ⟨σ, hσ⟩ ⟨τ, hτ⟩
      refine ⟨τ.trans σ, ?_⟩
      intro x hx
      simp only [Equiv.trans_apply]
      rw [hσ x hx, hτ x hx]

/-- The canonical color-renaming class of a switched word. -/
noncomputable def switchedClass {k N : ℕ} (base : ℕ → Fin k) (sites : List ℕ)
    (options : ℕ → Finset (Fin k)) (choices : SiteChoices sites options) :
    Quotient (wordColorSetoid k N) :=
  Quotient.mk _ (switchedWord (N := N) base sites options choices)

/-- Choice vectors remain distinct even after quotienting by all global color
renamings, when every color appears in the unchanged first half. -/
theorem switchedClass_injective {k N : ℕ} (base : ℕ → Fin k) (sites : List ℕ)
    (options : ℕ → Finset (Fin k)) (hsorted : sites.Pairwise (· < ·))
    (hupper : ∀ n ∈ sites, 0 < n ∧ n ≤ N ∧ N < 2*n)
    (hall : ∀ c, ∃ x, 0 < x ∧ 2*x ≤ N ∧ base x = c) :
    Function.Injective (switchedClass (N := N) base sites options) := by
  classical
  intro left right heq
  have hre : (wordColorSetoid k N).r (switchedWord (N := N) base sites options left)
      (switchedWord (N := N) base sites options right) := Quotient.exact heq
  obtain ⟨σ, hσ⟩ := hre
  have hren : ∀ x, 0 < x → x ≤ N →
      applySwitches base (choiceColor base sites options left) sites x =
        σ (applySwitches base (choiceColor base sites options right) sites x) := by
    intro x hx hxN
    exact hσ ⟨x, by omega⟩ hx
  have hchoices := choices_eq_of_renaming base _ _ sites hsorted hupper hall σ hren
  funext i
  apply Subtype.ext
  have hi : i.1 ∈ sites := List.mem_toFinset.mp i.2
  have he := hchoices i.1 hi
  simpa [choiceColor, i.2] using he

/-- Exact product count after quotienting the generated words by color renaming. -/
theorem switchedClass_count {k N : ℕ} (base : ℕ → Fin k) (sites : List ℕ)
    (options : ℕ → Finset (Fin k)) (hsorted : sites.Pairwise (· < ·))
    (hupper : ∀ n ∈ sites, 0 < n ∧ n ≤ N ∧ N < 2*n)
    (hall : ∀ c, ∃ x, 0 < x ∧ 2*x ≤ N ∧ base x = c) :
    letI : DecidableEq (Quotient (wordColorSetoid k N)) := Classical.decEq _
    (Finset.univ.image (switchedClass (N := N) base sites options)).card =
      ∏ i ∈ sites.toFinset, (options i).card := by
  classical
  let : DecidableEq (Quotient (wordColorSetoid k N)) := Classical.decEq _
  calc
    _ = (Finset.univ : Finset (SiteChoices sites options)).card := by
      exact Finset.card_image_of_injective _ (switchedClass_injective (N := N) base sites options hsorted hupper hall)
    _ = _ := by simpa using choice_product_card sites.toFinset options

end ClassicalSchur.UpperSwitch
