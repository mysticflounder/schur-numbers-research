import Mathlib

/-! Finite-domain projection for forbidden-assignment clauses. -/

namespace ClassicalSchur.ModularProjection545

abbrev Literal := ℕ × ℕ
abbrev Clause := Finset Literal
abbrev Formula := Finset Clause
abbrev Assignment := ℕ → ℕ

def Matches (v : Assignment) (clause : Clause) : Prop :=
  ∀ l ∈ clause, v l.1 = l.2

def Satisfies (v : Assignment) (formula : Formula) : Prop :=
  ∀ clause ∈ formula, ¬ Matches v clause

def residual (site : ℕ) (clause : Clause) : Clause :=
  clause.filter (fun l => l.1 ≠ site)

def Incident (site colour : ℕ) (clause : Clause) : Prop :=
  (site, colour) ∈ clause ∧ ∀ l ∈ clause, l.1 = site → l.2 = colour

instance (site colour : ℕ) (clause : Clause) : Decidable (Incident site colour clause) := by
  unfold Incident
  infer_instance

def resolvent (site : ℕ) (clauses : Formula) : Clause :=
  clauses.biUnion (residual site)

/-- Eliminate one site by resolving an incident clause for every colour. -/
def projectSite (formula : Formula) (site : ℕ) (domain : Finset ℕ) : Formula :=
  (formula.filter fun clause => ∀ l ∈ clause, l.1 ≠ site) ∪
    ((formula.powerset.filter fun choices =>
      ∀ colour ∈ domain, ∃ clause ∈ choices, Incident site colour clause).image (resolvent site))

theorem matches_residual_update (v : Assignment) (site colour : ℕ) (clause : Clause) :
    Matches (Function.update v site colour) (residual site clause) ↔ Matches v (residual site clause) := by
  simp only [Matches, residual, Finset.mem_filter]
  constructor <;> intro h l hl <;> have := h l hl <;> simpa [Function.update_of_ne hl.2] using this

theorem matches_update_of_incident (v : Assignment) (site colour : ℕ) (clause : Clause)
    (hi : Incident site colour clause) (hr : Matches v (residual site clause)) :
    Matches (Function.update v site colour) clause := by
  intro l hl
  by_cases hs : l.1 = site
  · have hc := hi.2 l hl hs
    simp [hs, hc]
  · have hc := hr l (Finset.mem_filter.mpr ⟨hl, hs⟩)
    simpa [Function.update_of_ne hs] using hc

theorem incident_of_matches_update (v : Assignment) (site colour : ℕ) (clause : Clause)
    (hm : Matches (Function.update v site colour) clause)
    (hs : ∃ l ∈ clause, l.1 = site) : Incident site colour clause := by
  obtain ⟨l, hl, hsite⟩ := hs
  have hcol := hm l hl
  have he : l.2 = colour := by simpa [hsite] using hcol.symm
  constructor
  · have hpair : l = (site, colour) := Prod.ext hsite he
    simpa [hpair] using hl
  · intro x hx hxs
    have h := hm x hx
    simpa [hxs] using h.symm

/-- Projection characterizes exactly the satisfying extensions at one site. -/
theorem projectSite_correct (formula : Formula) (site : ℕ) (domain : Finset ℕ)
    (v : Assignment) :
    Satisfies v (projectSite formula site domain) ↔
      ∃ colour ∈ domain, Satisfies (Function.update v site colour) formula := by
  classical
  constructor
  · intro hp
    by_contra hno
    have hbad : ∀ colour ∈ domain, ∃ clause ∈ formula,
        Matches (Function.update v site colour) clause := by
      intro colour hc
      by_contra h
      apply hno
      refine ⟨colour, hc, ?_⟩
      intro clause hf hm
      exact h ⟨clause, hf, hm⟩
    let choices := formula.filter fun clause => ∃ colour ∈ domain,
      Matches (Function.update v site colour) clause
    have hchoice : ∀ colour ∈ domain, ∃ clause ∈ choices, Incident site colour clause := by
      intro colour hc
      obtain ⟨clause, hf, hm⟩ := hbad colour hc
      have hs : ∃ l ∈ clause, l.1 = site := by
        by_contra hn
        have hnone : ∀ l ∈ clause, l.1 ≠ site := by
          intro l hl he
          exact hn ⟨l, hl, he⟩
        have hres : Matches v clause := by
          intro l hl
          have hh := hm l hl
          simpa [Function.update_of_ne (hnone l hl)] using hh
        have hin : clause ∈ projectSite formula site domain := by
          apply Finset.mem_union_left
          exact Finset.mem_filter.mpr ⟨hf, hnone⟩
        exact hp clause hin hres
      exact ⟨clause, Finset.mem_filter.mpr ⟨hf, colour, hc, hm⟩,
        incident_of_matches_update v site colour clause hm hs⟩
    have hsub : choices ⊆ formula := Finset.filter_subset _ _
    have hin : resolvent site choices ∈ projectSite formula site domain := by
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨choices, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hchoice⟩, rfl⟩
    apply hp _ hin
    intro l hl
    obtain ⟨clause, hc, hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨_, colour, _, hm⟩ := Finset.mem_filter.mp hc
    exact (matches_residual_update v site colour clause).mp (fun x hx => hm x (Finset.mem_filter.mp hx).1) l hl
  · rintro ⟨colour, hc, hs⟩ clause hcl hm
    rcases Finset.mem_union.mp hcl with hfixed | hres
    · obtain ⟨hf, hnone⟩ := Finset.mem_filter.mp hfixed
      apply hs clause hf
      intro l hl
      simpa [Function.update_of_ne (hnone l hl)] using hm l hl
    · obtain ⟨choices, hchoices, rfl⟩ := Finset.mem_image.mp hres
      obtain ⟨hsub, hchoice⟩ := Finset.mem_filter.mp hchoices
      obtain ⟨chosen, hchosen, hincident⟩ := hchoice colour hc
      apply hs chosen (Finset.mem_powerset.mp hsub hchosen)
      apply matches_update_of_incident v site colour chosen hincident
      intro l hl
      exact hm l (Finset.mem_biUnion.mpr ⟨chosen, hchosen, hl⟩)

/-- Projected clauses contain no literal at the eliminated site. -/
theorem projectSite_site_free (formula : Formula) (site : ℕ) (domain : Finset ℕ)
    (clause : Clause) (hc : clause ∈ projectSite formula site domain) :
    ∀ l ∈ clause, l.1 ≠ site := by
  classical
  rcases Finset.mem_union.mp hc with hf | hr
  · exact (Finset.mem_filter.mp hf).2
  · obtain ⟨choices, _, rfl⟩ := Finset.mem_image.mp hr
    intro l hl
    obtain ⟨_, _, hl⟩ := Finset.mem_biUnion.mp hl
    exact (Finset.mem_filter.mp hl).2

/-- Updating a removed site preserves satisfaction of the projected formula. -/
theorem projectSite_update (formula : Formula) (site colour : ℕ) (domain : Finset ℕ)
    (v : Assignment) (hv : Satisfies v (projectSite formula site domain)) :
    Satisfies (Function.update v site colour) (projectSite formula site domain) := by
  intro clause hc hm
  apply hv clause hc
  intro l hl
  have hn := projectSite_site_free formula site domain clause hc l hl
  simpa [Function.update_of_ne hn] using hm l hl

/-- Each target clause contains a clause from the source formula. -/
def Subsumes (source target : Formula) : Prop :=
  ∀ clause ∈ target, ∃ smaller ∈ source, smaller ⊆ clause

instance (source target : Formula) : Decidable (Subsumes source target) := by
  unfold Subsumes
  infer_instance

/-- A decidable coverage check for a supplied projected formula. -/
def checkSubsumes (source target : Formula) : Bool := decide (Subsumes source target)

theorem satisfies_of_subsumes {source target : Formula} (h : Subsumes source target)
    {v : Assignment} (hv : Satisfies v source) : Satisfies v target := by
  intro clause hc hm
  obtain ⟨smaller, hs, hsub⟩ := h clause hc
  exact hv smaller hs (fun l hl => hm l (hsub hl))

/-- A certificate can remove or replace redundant clauses in the exact projection.
Both checks are finite, and the resulting formula retains exactly the extensions. -/
theorem certified_projectSite (formula candidate : Formula) (site : ℕ) (domain : Finset ℕ)
    (hforward : checkSubsumes candidate (projectSite formula site domain) = true)
    (hbackward : checkSubsumes (projectSite formula site domain) candidate = true)
    (v : Assignment) :
    Satisfies v candidate ↔ ∃ colour ∈ domain,
      Satisfies (Function.update v site colour) formula := by
  have hf : Subsumes candidate (projectSite formula site domain) := of_decide_eq_true hforward
  have hb : Subsumes (projectSite formula site domain) candidate := of_decide_eq_true hbackward
  constructor
  · intro hv
    exact (projectSite_correct formula site domain v).mp (satisfies_of_subsumes hf hv)
  · intro hv
    exact satisfies_of_subsumes hb ((projectSite_correct formula site domain v).mpr hv)

/-- Enumerate one incident clause for each listed colour. -/
def resolveColours (formula : Formula) (site : ℕ) : List ℕ → Formula
  | [] => {∅}
  | colour :: rest =>
    (formula.filter (Incident site colour)).biUnion fun clause =>
      (resolveColours formula site rest).image fun tail => residual site clause ∪ tail

/-- Every enumerated resolvent arises from a family covering the colours. -/
theorem resolveColours_sound (formula : Formula) (site : ℕ) (colours : List ℕ)
    (clause : Clause) (hc : clause ∈ resolveColours formula site colours) :
    ∃ choices ⊆ formula, (∀ colour ∈ colours, ∃ c ∈ choices, Incident site colour c) ∧
      clause = resolvent site choices := by
  induction colours generalizing clause with
  | nil =>
    simp only [resolveColours, Finset.mem_singleton] at hc
    subst clause
    exact ⟨∅, Finset.empty_subset _, by simp, by simp [resolvent]⟩
  | cons colour rest ih =>
    simp only [resolveColours, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hc
    obtain ⟨head, ⟨hf, hi⟩, tail, ht, rfl⟩ := hc
    obtain ⟨choices, hsub, hcover, heq⟩ := ih tail ht
    refine ⟨insert head choices, Finset.insert_subset hf hsub, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨head, Finset.mem_insert_self _ _, hi⟩
      · obtain ⟨c, hc, hi⟩ := hcover c hc
        exact ⟨c, Finset.mem_insert_of_mem hc, hi⟩
    · rw [heq]
      simp [resolvent]

/-- Each family covering the colours contains an enumerated sub-resolvent. -/
theorem resolveColours_complete (formula : Formula) (site : ℕ) (colours : List ℕ)
    (choices : Formula) (hsub : choices ⊆ formula)
    (hcover : ∀ colour ∈ colours, ∃ c ∈ choices, Incident site colour c) :
    ∃ clause ∈ resolveColours formula site colours, clause ⊆ resolvent site choices := by
  induction colours with
  | nil => exact ⟨∅, by simp [resolveColours], Finset.empty_subset _⟩
  | cons colour rest ih =>
    obtain ⟨head, hh, hi⟩ := hcover colour (by simp)
    obtain ⟨tail, ht, htail⟩ := ih (fun c hc => hcover c (by simp [hc]))
    refine ⟨residual site head ∪ tail, ?_, ?_⟩
    · simp only [resolveColours, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      exact ⟨head, ⟨hsub hh, hi⟩, tail, ht, rfl⟩
    · apply Finset.union_subset
      · intro l hl
        exact Finset.mem_biUnion.mpr ⟨head, hh, hl⟩
      · exact htail

/-- Executable projection that enumerates colour choices, rather than all
subsets of the input formula. -/
def projectColours (formula : Formula) (site : ℕ) (colours : List ℕ) : Formula :=
  (formula.filter fun clause => ∀ l ∈ clause, l.1 ≠ site) ∪
    resolveColours formula site colours

theorem projectColours_correct (formula : Formula) (site : ℕ) (colours : List ℕ)
    (v : Assignment) :
    Satisfies v (projectColours formula site colours) ↔
      ∃ colour ∈ colours, Satisfies (Function.update v site colour) formula := by
  classical
  have hf : Subsumes (projectColours formula site colours)
      (projectSite formula site colours.toFinset) := by
    intro clause hc
    simp only [projectSite, Finset.mem_union] at hc
    rcases hc with hf | hr
    · exact ⟨clause, Finset.mem_union_left _ hf, Finset.Subset.rfl⟩
    · obtain ⟨choices, hc, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hsub, hcover⟩ := Finset.mem_filter.mp hc
      obtain ⟨smaller, hs, hsubset⟩ := resolveColours_complete formula site colours choices
        (Finset.mem_powerset.mp hsub) (by simpa using hcover)
      exact ⟨smaller, Finset.mem_union_right _ hs, hsubset⟩
  have hb : Subsumes (projectSite formula site colours.toFinset)
      (projectColours formula site colours) := by
    intro clause hc
    simp only [projectColours, Finset.mem_union] at hc
    rcases hc with hf | hr
    · exact ⟨clause, Finset.mem_union_left _ hf, Finset.Subset.rfl⟩
    · obtain ⟨choices, hsub, hcover, heq⟩ := resolveColours_sound formula site colours clause hr
      subst clause
      refine ⟨resolvent site choices, Finset.mem_union_right _ ?_, Finset.Subset.rfl⟩
      exact Finset.mem_image.mpr ⟨choices, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hsub, by simpa using hcover⟩, rfl⟩
  constructor
  · intro hv
    simpa using (projectSite_correct formula site colours.toFinset v).mp
      (satisfies_of_subsumes hf hv)
  · intro hv
    apply satisfies_of_subsumes hb
    apply (projectSite_correct formula site colours.toFinset v).mpr
    simpa using hv

/-- Lists provide a portable representation for generated certificates. -/
def formulaOfLists (clauses : List (List Literal)) : Formula :=
  clauses.toFinset.image List.toFinset

/-- A matching assignment cannot give one site two different colours. -/
def Consistent (clause : Clause) : Prop :=
  ∀ a ∈ clause, ∀ b ∈ clause, a.1 = b.1 → a.2 = b.2

instance (clause : Clause) : Decidable (Consistent clause) := by
  unfold Consistent
  infer_instance

def dropInconsistent (formula : Formula) : Formula := formula.filter Consistent

theorem matches_consistent {v : Assignment} {clause : Clause} (hm : Matches v clause) :
    Consistent clause := by
  intro a ha b hb hs
  have h1 := hm a ha
  have h2 := hm b hb
  rw [hs] at h1
  exact h1.symm.trans h2

/-- Removing clauses that cannot match any assignment preserves satisfaction. -/
theorem satisfies_dropInconsistent (v : Assignment) (formula : Formula) :
    Satisfies v (dropInconsistent formula) ↔ Satisfies v formula := by
  constructor
  · intro h clause hc hm
    apply h clause (Finset.mem_filter.mpr ⟨hc, matches_consistent hm⟩) hm
  · intro h clause hc
    exact h clause (Finset.mem_filter.mp hc).1

def projectLists (clauses : List (List Literal)) (site : ℕ) (colours : List ℕ) : Formula :=
  dropInconsistent (projectColours (formulaOfLists clauses) site colours)

/-- Validate a compact candidate by checking subsumption in both directions. -/
def checkProjection (clauses candidate : List (List Literal)) (site : ℕ)
    (colours : List ℕ) : Bool :=
  checkSubsumes (formulaOfLists candidate) (projectLists clauses site colours) &&
    checkSubsumes (projectLists clauses site colours) (formulaOfLists candidate)

theorem checkProjection_correct (clauses candidate : List (List Literal))
    (site : ℕ) (colours : List ℕ)
    (hcheck : checkProjection clauses candidate site colours = true) (v : Assignment) :
    Satisfies v (formulaOfLists candidate) ↔
      ∃ colour ∈ colours, Satisfies (Function.update v site colour) (formulaOfLists clauses) := by
  have ⟨hf, hb⟩ := Bool.and_eq_true_iff.mp hcheck
  have hforward : Subsumes (formulaOfLists candidate) (projectLists clauses site colours) :=
    of_decide_eq_true hf
  have hbackward : Subsumes (projectLists clauses site colours) (formulaOfLists candidate) :=
    of_decide_eq_true hb
  constructor
  · intro hv
    apply (projectColours_correct _ site colours v).mp
    exact (satisfies_dropInconsistent v _).mp (satisfies_of_subsumes hforward hv)
  · intro hv
    apply satisfies_of_subsumes hbackward
    exact (satisfies_dropInconsistent v _).mpr ((projectColours_correct _ site colours v).mpr hv)

/-- One line of a projection certificate. -/
structure ProjectionStep where
  site : ℕ
  colours : List ℕ
  result : List (List Literal)

/-- Check every candidate in a projection certificate. -/
def checkTrace (initial : List (List Literal)) : List ProjectionStep → Bool
  | [] => true
  | step :: rest => checkProjection initial step.result step.site step.colours &&
      checkTrace step.result rest

/-- Final clause list named by a projection certificate. -/
def traceResult (initial : List (List Literal)) : List ProjectionStep → List (List Literal)
  | [] => initial
  | step :: rest => traceResult step.result rest

theorem checkedCandidate_update (initial : List (List Literal)) (step : ProjectionStep)
    (hcheck : checkProjection initial step.result step.site step.colours = true)
    (v : Assignment) (colour : ℕ) (hv : Satisfies v (formulaOfLists step.result)) :
    Satisfies (Function.update v step.site colour) (formulaOfLists step.result) := by
  obtain ⟨c, hc, hs⟩ := (checkProjection_correct initial step.result step.site step.colours hcheck v).mp hv
  apply (checkProjection_correct initial step.result step.site step.colours hcheck _).mpr
  refine ⟨c, hc, ?_⟩
  simpa using hs

/-- A checked trace gives exactly the satisfying assignments on the retained sites. -/
theorem checkTrace_correct (initial : List (List Literal)) (steps : List ProjectionStep)
    (hnodup : (steps.map ProjectionStep.site).Nodup)
    (hcheck : checkTrace initial steps = true) (v : Assignment) :
    Satisfies v (formulaOfLists (traceResult initial steps)) ↔
      ∃ w : Assignment, (∀ x, x ∉ steps.map ProjectionStep.site → w x = v x) ∧
        (∀ step ∈ steps, w step.site ∈ step.colours) ∧
        Satisfies w (formulaOfLists initial) := by
  induction steps generalizing initial v with
  | nil =>
    simp only [traceResult]
    constructor
    · intro hv
      exact ⟨v, fun _ _ => rfl, fun step h => by simp at h, hv⟩
    · rintro ⟨w, heq, _, hw⟩
      have h : w = v := funext (fun x => heq x (by simp))
      simpa [h] using hw
  | cons step rest ih =>
    have hn := List.nodup_cons.mp hnodup
    have ⟨hc, hrest⟩ := Bool.and_eq_true_iff.mp hcheck
    simp only [traceResult]
    rw [ih step.result hn.2 hrest]
    constructor
    · rintro ⟨w, heq, hdom, hw⟩
      obtain ⟨colour, hc', hs⟩ :=
        (checkProjection_correct initial step.result step.site step.colours hc w).mp hw
      refine ⟨Function.update w step.site colour, ?_, ?_, hs⟩
      · intro x hx
        have hxsite : x ≠ step.site := by simp only [List.map_cons, List.mem_cons, not_or] at hx; exact hx.1
        have hxrest : x ∉ rest.map ProjectionStep.site := by simp only [List.map_cons, List.mem_cons, not_or] at hx; exact hx.2
        simpa [Function.update_of_ne hxsite] using heq x hxrest
      · intro other ho
        rcases List.mem_cons.mp ho with rfl | ho
        · simpa using hc'
        · have hxsite : other.site ≠ step.site := by
            intro he
            apply hn.1
            exact List.mem_map.mpr ⟨other, ho, he⟩
          simpa [Function.update_of_ne hxsite] using hdom other ho
    · rintro ⟨w, heq, hdom, hw⟩
      let w' := Function.update w step.site (v step.site)
      refine ⟨w', ?_, ?_, ?_⟩
      · intro x hx
        by_cases hs : x = step.site
        · subst x
          simp [w']
        · have hxall : x ∉ (step :: rest).map ProjectionStep.site := by simp [hx, hs]
          simpa [w', Function.update_of_ne hs] using heq x hxall
      · intro other ho
        have hxsite : other.site ≠ step.site := by
          intro he
          apply hn.1
          exact List.mem_map.mpr ⟨other, ho, he⟩
        simpa [w', Function.update_of_ne hxsite] using hdom other (by simp [ho])
      · apply checkedCandidate_update initial step hc
        apply (checkProjection_correct initial step.result step.site step.colours hc w).mpr
        refine ⟨w step.site, hdom step (by simp), ?_⟩
        simpa using hw

/-- Iterated projection in the order given. -/
def projectSites (domain : ℕ → Finset ℕ) : List ℕ → Formula → Formula
  | [], formula => formula
  | site :: rest, formula => projectSites domain rest (projectSite formula site (domain site))

/-- Projecting distinct sites preserves exactly the satisfying assignments on
the sites that remain, with the stated domains on the eliminated sites. -/
theorem projectSites_correct (domain : ℕ → Finset ℕ) (sites : List ℕ)
    (hnodup : sites.Nodup) (formula : Formula) (v : Assignment) :
    Satisfies v (projectSites domain sites formula) ↔
      ∃ w : Assignment, (∀ x, x ∉ sites → w x = v x) ∧
        (∀ x ∈ sites, w x ∈ domain x) ∧ Satisfies w formula := by
  induction sites generalizing formula v with
  | nil =>
    simp only [projectSites]
    constructor
    · intro hv
      exact ⟨v, fun _ _ => rfl, fun x hx => by simp at hx, hv⟩
    · rintro ⟨w, heq, _, hw⟩
      have : w = v := funext (fun x => heq x (by simp))
      simpa [this] using hw
  | cons site rest ih =>
    have hn := List.nodup_cons.mp hnodup
    simp only [projectSites]
    rw [ih hn.2]
    constructor
    · rintro ⟨w, heq, hdom, hw⟩
      obtain ⟨colour, hc, hs⟩ := (projectSite_correct formula site (domain site) w).mp hw
      refine ⟨Function.update w site colour, ?_, ?_, hs⟩
      · intro x hx
        have hxsite : x ≠ site := by simp only [List.mem_cons, not_or] at hx; exact hx.1
        have hxrest : x ∉ rest := by simp only [List.mem_cons, not_or] at hx; exact hx.2
        simpa [Function.update_of_ne hxsite] using heq x hxrest
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simpa using hc
        · have hxsite : x ≠ site := by intro he; subst x; exact hn.1 hx
          simpa [Function.update_of_ne hxsite] using hdom x hx
    · rintro ⟨w, heq, hdom, hw⟩
      let w' := Function.update w site (v site)
      refine ⟨w', ?_, ?_, ?_⟩
      · intro x hx
        by_cases hs : x = site
        · subst x
          simp [w']
        · have hxall : x ∉ site :: rest := by simp [hx, hs]
          simpa [w', Function.update_of_ne hs] using heq x hxall
      · intro x hx
        have hxsite : x ≠ site := by intro he; subst x; exact hn.1 hx
        simpa [w', Function.update_of_ne hxsite] using hdom x (by simp [hx])
      · apply projectSite_update
        apply (projectSite_correct formula site (domain site) w).mpr
        refine ⟨w site, hdom site (by simp), ?_⟩
        simpa using hw

end ClassicalSchur.ModularProjection545
