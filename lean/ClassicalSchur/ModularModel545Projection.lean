import ClassicalSchur.ModularModel545Search
import ClassicalSchur.ModularProjection545

namespace ClassicalSchur.Locked545.ModularModel
open ModularProjection545

private theorem checkTrace_append (initial : List Clause) (xs ys : List ProjectionStep) :
    checkTrace initial (xs ++ ys) =
      (checkTrace initial xs && checkTrace (traceResult initial xs) ys) := by
  induction xs generalizing initial with
  | nil => simp [checkTrace, traceResult]
  | cons step xs ih =>
    simp [checkTrace, traceResult, ih, Bool.and_assoc]

theorem checkTrace_of_take_drop (k : Nat) {initial : List Clause}
    {steps : List ProjectionStep}
    (hfirst : checkTrace initial (steps.take k) = true)
    (hrest : checkTrace (traceResult initial (steps.take k)) (steps.drop k) = true) :
    checkTrace initial steps = true := by
  rw [← List.take_append_drop k steps, checkTrace_append, hfirst, hrest]
  rfl

def rowAllowed (m : List Nat) (r : Row) : Bool :=
  (sites r).all fun i => has m i r.2.2

def activeClauses (m : List Nat) (rs : List Row) : List Clause :=
  ((rs.filter (fun r => r.1 + r.2.1 < 546 && rowAllowed m r)).map (clause m))

theorem satisfies_iff_avoids (a : Nat → Nat) (qs : List Clause) :
    Satisfies a (formulaOfLists qs) ↔ avoids a qs := by
  constructor
  · intro h q hq hfire
    apply h q.toFinset (Finset.mem_image.mpr ⟨q,List.mem_toFinset.mpr hq,rfl⟩)
    intro p hp
    exact hfire p (List.mem_toFinset.mp hp)
  · intro h q hq hfire
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    exact h r (List.mem_toFinset.mp hr) (fun p hp => hfire p (List.mem_toFinset.mpr hp))

theorem active_avoids_of_proper {m : List Nat} {rs : List Row} {w : Nat → Fin 6}
    (hd : domainAssignment m w) (hw : rs.all rowWindow = true) (hp : SchurColoring 545 w) :
    avoids (fun i => (w i).val) (activeClauses m rs) := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hr, ht⟩ := List.mem_filter.mp hr
  simp only [Bool.and_eq_true] at ht
  exact avoids_of_proper hd hw hp _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,ht.1⟩,rfl⟩)

theorem proper_of_active {m : List Nat} {rs : List Row} {w : Nat → Fin 6}
    (hr : allRowsOK m rs = true) (hd : domainAssignment m w)
    (hv : avoids (fun i => (w i).val) (activeClauses m rs)) : SchurColoring 545 w := by
  have bit (i : Nat) (hi : 0 < i) (hj : i < 546) : has m i (w i).val = true := by
    have h := hd i
    simpa [content,hi,hj] using h
  have ex (a b : Nat) (ha : 0 < a) (hord : a ≤ b) (hab : a+b ≤ 545)
      (he : w a = w b) (hz : w (a+b) = w a) : False := by
    let c := (w a).val
    have hr' : result (a,b,c) = a+b := Nat.mod_eq_of_lt (by change a+b < 546; omega)
    have ba := bit a ha (by omega)
    have bb := bit b (by omega) (by omega)
    rw [← he] at bb
    have bz := bit (a+b) (by omega) (by omega)
    rw [hz, ← hr'] at bz
    have h := List.all_eq_true.mp hr c (List.mem_range.mpr (w a).isLt)
    have hit := ImageCheck.checkModularSums_sound h (show a < 546 by omega)
      (show b < 546 by omega) ba bb bz
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hit
    rcases hit with ((h' | h') | h') | hit
    · omega
    · omega
    · omega
    obtain ⟨⟨x,y,d⟩, hm, hxy⟩ := List.mem_map.mp hit
    obtain ⟨hm, hcol⟩ := List.mem_filter.mp hm
    simp only [beq_iff_eq] at hcol
    simp only [Prod.mk.injEq] at hxy
    have hrow : (x,y,d) = (a,b,c) := Prod.ext hxy.1 (Prod.ext hxy.2 hcol)
    rw [hrow] at hm
    have hc : rowAllowed m (a,b,c) = true := by
      simp [rowAllowed,sites,ba,bb,bz,c]
    have hmem : clause m (a,b,c) ∈ activeClauses m rs :=
      List.mem_map.mpr ⟨(a,b,c),List.mem_filter.mpr
        ⟨hm,by simp [hc, show a+b < 546 by omega]⟩,rfl⟩
    apply hv _ hmem
    apply (fires_clause hd _).mpr
    intro i hi
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · rfl
    · exact congrArg Fin.val he.symm
    · rw [hr', hz]
  intro a b ha hb hab he hres
  rcases le_total a b with h | h
  · exact ex a b ha h hab he hres
  · exact ex b a hb h (by omega) he.symm (by rw [Nat.add_comm, hres, he])

def fixedOK (K m : List Nat) : Bool :=
  sites545.all fun i =>
    let c := K[i-1]?.getD 6
    6 ≤ c || (content m i).all (· == c)

theorem completes_of_fixedOK {K m : List Nat} {w : Nat → Fin 6}
    (hc : fixedOK K m = true) (hw : domainAssignment m w) : Completes K w := by
  intro i c hi hl he hlt
  have h := List.all_eq_true.mp hc i (mem_sites545 hi (by omega))
  simp only [he, Option.getD_some, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · simpa using List.all_eq_true.mp h (w i).val (hw i)

theorem projected_iff {K m : List Nat} {rs : List Row}
    (hf : fixedOK K m = true) (hr : allRowsOK m rs = true) (hw : rs.all rowWindow = true)
    (steps : List ProjectionStep)
    (hn : (steps.map ProjectionStep.site).Nodup)
    (ht : checkTrace (activeClauses m rs) steps = true)
    (hdom : ∀ step ∈ steps, step.colours = content m step.site)
    (a : Nat → Nat)
    (ha : ∀ i, i ∉ steps.map ProjectionStep.site → a i ∈ content m i) :
    avoids a (traceResult (activeClauses m rs) steps) ↔
      ∃ w : Nat → Fin 6, Completes K w ∧ SchurColoring 545 w ∧ domainAssignment m w ∧
        ∀ i, i ∉ steps.map ProjectionStep.site → (w i).val = a i := by
  rw [← satisfies_iff_avoids, checkTrace_correct _ _ hn ht]
  constructor
  · rintro ⟨v,he,hc,hv⟩
    have hm (i : Nat) : v i ∈ content m i := by
      by_cases hi : i ∈ steps.map ProjectionStep.site
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
        simpa [hdom s hs] using hc s hs
      · rw [he i hi]
        exact ha i hi
    have hv6 (i : Nat) : v i < 6 := by
      have hf' := hm i
      unfold content at hf'
      split at hf'
      · exact List.mem_range.mp (List.mem_filter.mp hf').1
      · exact List.mem_range.mp hf'
    let w (i : Nat) : Fin 6 := ⟨v i,hv6 i⟩
    exact ⟨w,completes_of_fixedOK hf hm,proper_of_active hr hm ((satisfies_iff_avoids _ _).mp hv),hm,he⟩
  · rintro ⟨w,_,hp,hd,he⟩
    refine ⟨fun i => (w i).val,he,?_,?_⟩
    · intro step hm
      rw [hdom step hm]
      exact hd _
    · exact (satisfies_iff_avoids _ _).mpr (active_avoids_of_proper hd hw hp)

def sameLiterals (a b : Clause) : Bool := a.all b.contains && b.all a.contains

abbrev Delta := Nat × List Clause × List Clause

/-- Recover each candidate from the previous formula and the recorded changes. -/
def expandTrace (m : List Nat) (qs : List Clause) : List Delta → List ProjectionStep
  | [] => []
  | (site, removed, added) :: rest =>
    let next := (qs.filter (fun q => !(removed.any (sameLiterals q)))) ++ added
    ⟨site,content m site,next⟩ :: expandTrace m next rest

theorem expandTrace_domains (m : List Nat) (qs : List Clause) (ds : List Delta) :
    ∀ step ∈ expandTrace m qs ds, step.colours = content m step.site := by
  induction ds generalizing qs with
  | nil => simp [expandTrace]
  | cons d ds ih =>
    rcases d with ⟨i, removed, added⟩
    intro step hs
    simp only [expandTrace, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rfl
    · exact ih _ step hs

def sameClauses (a b : List Clause) : Bool :=
  a.all (fun q => b.any (sameLiterals q)) && b.all (fun q => a.any (sameLiterals q))

theorem fires_of_sameLiterals (a : Nat → Nat) {l r : Clause}
    (h : sameLiterals l r = true) (hl : fires a l) : fires a r := by
  intro t ht
  have hh := Bool.and_eq_true_iff.mp h
  exact hl t (by simpa using List.all_eq_true.mp hh.2 t ht)

theorem avoids_of_sameClauses (a : Nat → Nat) {l r : List Clause}
    (h : sameClauses l r = true) : avoids a l ↔ avoids a r := by
  simp only [sameClauses, Bool.and_eq_true] at h
  constructor
  · intro hl q hq hq'
    obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 q hq)
    exact hl t ht (fires_of_sameLiterals a he hq')
  · intro hr q hq hq'
    obtain ⟨t,ht,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1 q hq)
    exact hr t ht (fires_of_sameLiterals a he hq')

def visibleOK (visible hidden : List Nat) (clauses : List Clause) : Bool :=
  visible.all (fun i => !hidden.contains i) &&
    clauses.all (fun q => q.all (fun p => visible.contains p.1))

theorem catalogue_extension {K m n : List Nat} {hs : List (List Hint)}
    {rs : List Row} {certs : List Refutation} {steps : List ProjectionStep}
    {visible : List Nat} {bans : List Clause}
    (hd : domainOK K m hs = true) (hr : allRowsOK n rs = true)
    (hw : rs.all rowWindow = true) (hf : fixedOK K n = true)
    (hbad : refutationsOK m (ordinaryClauses m rs) certs = true)
    (hnarrow : narrowOK m n certs = true)
    (hn : (steps.map ProjectionStep.site).Nodup)
    (ht : checkTrace (activeClauses n rs) steps = true)
    (hdom : ∀ step ∈ steps, step.colours = content n step.site)
    (hsame : sameClauses (traceResult (activeClauses n rs) steps) bans = true)
    (hvis : visibleOK visible (steps.map ProjectionStep.site) bans = true)
    (hne : sites545.all (fun i => !(content n i).isEmpty) = true) (a : Nat → Nat) :
    ((∀ i ∈ visible, a i ∈ content n i) ∧ avoids a bans) ↔
      ∃ w : Nat → Fin 6, Completes K w ∧ SchurColoring 545 w ∧
        ∀ i ∈ visible, (w i).val = a i := by
  have side := hvis
  simp only [visibleOK, Bool.and_eq_true] at side
  have nh (i : Nat) (hi : i ∈ visible) : i ∉ steps.map ProjectionStep.site := by
    simpa using List.all_eq_true.mp side.1 i hi
  have support (q : Clause) (hq : q ∈ bans) (p : Literal) (hp : p ∈ q) : p.1 ∈ visible := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp side.2 q hq) p hp
  have transfer (a b : Nat → Nat) (he : ∀ i ∈ visible, b i = a i)
      (h : avoids a bans) : avoids b bans := by
    intro q hq hfire
    apply h q hq
    intro p hp
    rw [← he _ (support q hq p hp)]
    exact hfire p hp
  have eqBans (a : Nat → Nat) : avoids a bans ↔
      avoids a (traceResult (activeClauses n rs) steps) :=
    (avoids_of_sameClauses a hsame).symm
  constructor
  · rintro ⟨ha,hban⟩
    let seed (i : Nat) := if i ∈ visible then a i else (content n i).headD 0
    have seedDomain (i : Nat) (_ : i ∉ steps.map ProjectionStep.site) :
        seed i ∈ content n i := by
      by_cases hi : i ∈ visible
      · simpa [seed,hi] using ha i hi
      · have he : content n i ≠ [] := by
          by_cases hh : 0 < i ∧ i < 546
          · simpa using List.all_eq_true.mp hne i (mem_sites545 hh.1 hh.2)
          · simp [content,hh]
        cases hc : content n i with
        | nil => exact (he hc).elim
        | cons hd tl => simp [seed,hi,hc]
    obtain ⟨w,hc,hp,_,he⟩ := (projected_iff hf hr hw steps hn ht hdom seed seedDomain).mp
      ((eqBans seed).mp (transfer a seed (by intro i hi; simp [seed,hi]) hban))
    refine ⟨w,hc,hp,fun i hi => ?_⟩
    simpa [seed,hi] using he i (nh i hi)
  · rintro ⟨w,hc,hp,he⟩
    let v (i : Nat) := (w i).val
    have old := domainAssignment_of_checked hd hc hp
    have dm := domainAssignment_narrow old (avoids_of_proper old hw hp) hbad hnarrow
    refine ⟨fun i hi => he i hi ▸ dm i, ?_⟩
    have hb := (projected_iff hf hr hw steps hn ht hdom v (fun i _ => dm i)).mpr
      ⟨w,hc,hp,dm,fun _ _ => rfl⟩
    exact transfer v a (fun i hi => (he i hi).symm) ((eqBans v).mpr hb)

end ClassicalSchur.Locked545.ModularModel
