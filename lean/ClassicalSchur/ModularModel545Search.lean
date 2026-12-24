import ClassicalSchur.ModularModel545

namespace ClassicalSchur.Locked545.ModularModel

def content (m : List Nat) (i : Nat) : List Nat :=
  if 0 < i && i < 546 then (List.range 6).filter (has m i) else List.range 6

def fires (a : Nat → Nat) (q : Clause) : Prop := ∀ p ∈ q, a p.1 = p.2
def avoids (a : Nat → Nat) (qs : List Clause) : Prop := ∀ q ∈ qs, ¬ fires a q

def restrict (i c : Nat) (qs : List Clause) : List Clause :=
  qs.filterMap fun q =>
    if q.any (fun p => p.1 == i && p.2 != c) then none
    else some (q.filter (fun p => p.1 != i))

theorem avoids_restrict {a : Nat → Nat} {qs : List Clause} {i c : Nat}
    (ha : a i = c) (h : avoids a qs) : avoids a (restrict i c qs) := by
  intro q hq hfire
  obtain ⟨old, hm, hval⟩ := List.mem_filterMap.mp hq
  split at hval
  · contradiction
  rename_i hgood
  cases hval
  apply h old hm
  intro p hp
  by_cases he : p.1 = i
  · rw [he, ha]
    by_contra hn
    apply hgood
    exact List.any_eq_true.mpr ⟨p,hp,by simp [he, Ne.symm hn]⟩
  · exact hfire p (List.mem_filter.mpr ⟨hp, by simpa⟩)

def assume (q : Clause) (qs : List Clause) : List Clause :=
  q.foldl (fun f (i,c) => restrict i c f) qs

private theorem avoids_assume {a : Nat → Nat} {q : Clause} {qs : List Clause}
    (hf : fires a q) (ha : avoids a qs) : avoids a (assume q qs) := by
  induction q generalizing qs with
  | nil => exact ha
  | cons p ps ih =>
    apply ih (fun r hr => hf r (List.mem_cons_of_mem _ hr))
    exact avoids_restrict (hf p (by simp)) ha

/-- A positive answer certifies that every branch violates a clause. -/
def reject (m : List Nat) : Nat → List Clause → Bool
  | 0, qs => qs.contains []
  | fuel+1, qs =>
    if qs.contains [] then true
    else
      match (qs.find? (fun q => q.length == 1)).or qs.head? with
      | some ((i,_) :: _) =>
        (content m i).all fun c => reject m fuel (restrict i c qs)
      | _ => false

theorem reject_sound {m : List Nat} {a : Nat → Nat}
    (hd : ∀ i, a i ∈ content m i) {fuel : Nat} {qs : List Clause}
    (h : reject m fuel qs = true) : ¬ avoids a qs := by
  intro hv
  induction fuel generalizing qs with
  | zero =>
    exact hv [] (by simpa [reject] using h) (by simp [fires])
  | succ fuel ih =>
    by_cases he : qs.contains [] = true
    · exact hv [] (by simpa using he) (by simp [fires])
    simp only [reject, he, Bool.false_eq_true, ite_false] at h
    split at h
    · exact ih (List.all_eq_true.mp h _ (hd _)) (avoids_restrict rfl hv)
    · contradiction

theorem implies_of_reject {m : List Nat} {a : Nat → Nat} {qs : List Clause} {q : Clause}
    (hd : ∀ i, a i ∈ content m i) (ha : avoids a qs)
    (h : reject m fuel (assume q qs) = true) : ¬ fires a q :=
  fun hf => reject_sound hd h (avoids_assume hf ha)

def domainAssignment (m : List Nat) (w : Nat → Fin 6) : Prop :=
  ∀ i, (w i).val ∈ content m i

theorem domainAssignment_of_checked {K m : List Nat} {hs : List (List Hint)}
    {w : Nat → Fin 6} (hd : domainOK K m hs = true)
    (hc : Completes K w) (hp : SchurColoring 545 w) : domainAssignment m w := by
  intro i
  by_cases h : 0 < i ∧ i < 546
  · have ht := has_of_domainOK hd hc hp h.1 h.2
    simp [content,h.1,h.2,ht]
  · simp [content,h]

def clause (m : List Nat) (r : Row) : Clause :=
  ((sites r).filter fun i => !(content m i).all (· == r.2.2)).map (·,r.2.2)

theorem fires_clause {m : List Nat} {w : Nat → Fin 6} (hd : domainAssignment m w) (r : Row) :
    fires (fun i => (w i).val) (clause m r) ↔ holds w r := by
  constructor
  · intro h i hi
    by_cases he : (content m i).all (· == r.2.2) = true
    · simpa using List.all_eq_true.mp he _ (hd i)
    · exact h (i,r.2.2) (List.mem_map.mpr ⟨i,List.mem_filter.mpr
        ⟨hi,by cases hh : (content m i).all (· == r.2.2) <;> simp_all only [Bool.not_false, not_true_eq_false]⟩,rfl⟩)
  · intro h p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact h i (List.mem_filter.mp hi).1

def ordinaryClauses (m : List Nat) (rs : List Row) : List Clause :=
  (rs.filter (fun r => r.1 + r.2.1 < 546)).map (clause m)

theorem avoids_of_proper {m : List Nat} {rs : List Row} {w : Nat → Fin 6}
    (hd : domainAssignment m w) (hw : rs.all rowWindow = true) (hp : SchurColoring 545 w) :
    avoids (fun i => (w i).val) (ordinaryClauses m rs) := by
  intro q hq hf
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hr, ht⟩ := List.mem_filter.mp hr
  have h := List.all_eq_true.mp hw r hr
  simp only [rowWindow, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs : r.1 + r.2.1 < 546 := of_decide_eq_true ht
  have hz : result r = r.1 + r.2.1 := Nat.mod_eq_of_lt hs
  have hold := (fires_clause hd r).mp hf
  have ha := hold r.1 (by simp [sites])
  have hb := hold r.2.1 (by simp [sites])
  have hc := hold (result r) (by simp [sites])
  rw [hz] at hc
  exact hp _ _ h.1.1.1.1 (by omega) (by omega) (Fin.ext (ha.trans hb.symm))
    (Fin.ext (hc.trans ha.symm))

abbrev Refutation := Clause × List Clause

def refutationsOK (m : List Nat) (qs : List Clause) (certs : List Refutation) : Bool :=
  certs.all fun (q, core) => core.all qs.contains && reject m 32 (assume q core)

theorem refutes {m : List Nat} {qs : List Clause} {certs : List Refutation} {q : Clause}
    {a : Nat → Nat} (hd : ∀ i, a i ∈ content m i) (ha : avoids a qs)
    (hc : refutationsOK m qs certs = true) (hm : q ∈ certs.map Prod.fst) : ¬ fires a q := by
  obtain ⟨⟨q', core⟩, hrow, equality⟩ := List.mem_map.mp hm
  change q' = q at equality
  subst q'
  have hcheck := List.all_eq_true.mp hc (q,core) hrow
  simp only [Bool.and_eq_true] at hcheck
  apply implies_of_reject hd _ hcheck.2
  intro p hp
  apply ha p
  simpa using List.all_eq_true.mp hcheck.1 p hp

def narrowOK (m n : List Nat) (certs : List Refutation) : Bool :=
  let ruled := certs.map Prod.fst
  sites545.all fun i => (content m i).all fun c =>
    (content n i).contains c || ruled.contains [(i,c)]

theorem domainAssignment_narrow {m n : List Nat} {w : Nat → Fin 6} {qs : List Clause}
    {certs : List Refutation}
    (hd : domainAssignment m w) (ha : avoids (fun i => (w i).val) qs)
    (hc : refutationsOK m qs certs = true) (h : narrowOK m n certs = true) :
    domainAssignment n w := by
  intro i
  by_cases hi : 0 < i ∧ i < 546
  · let c := (w i).val
    have hsite : i ∈ sites545 :=
      List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), by omega⟩
    have hm := List.all_eq_true.mp h i hsite
    have ht := List.all_eq_true.mp hm c (hd i)
    simp only [Bool.or_eq_true] at ht
    rcases ht with hh | hh
    · simpa using hh
    · exact (refutes hd ha hc (by simpa using hh) (by simp [fires,c])).elim
  · simp [content,hi]

def wraps (rs : List Row) : List Row := rs.filter fun r => 546 < r.1 + r.2.1

def reducedOK (m : List Nat) (certs : List Refutation) (rs keep : List Row) : Bool :=
  let ruled := certs.map Prod.fst
  keep.all (wraps rs).contains &&
    (wraps rs).all fun r => keep.contains r || ruled.contains (clause m r)

theorem formula_of_reduced {K m n : List Nat} {hs : List (List Hint)} {rs keep : List Row}
    {certs : List Refutation}
    (hd : domainOK K m hs = true) (hr : allRowsOK m rs = true)
    (hw : rs.all rowWindow = true) (ht : refutationsOK m (ordinaryClauses m rs) certs = true)
    (hn : narrowOK m n certs = true)
    (hk : reducedOK m certs rs keep = true)
    {w : Nat → Fin 6} (hf : Completes K w) (hp : SchurColoring 545 w) (x y : Nat) :
    ModularPair w x y ↔ ∃ c, (x,y,c) ∈ keep ∧ fires (fun i => (w i).val) (clause n (x,y,c)) := by
  have domain := domainAssignment_of_checked hd hf hp
  have avoid := avoids_of_proper domain hw hp
  have dn := domainAssignment_narrow domain avoid ht hn
  have both : keep.all (wraps rs).contains = true ∧
      (wraps rs).all (fun r => keep.contains r || (certs.map Prod.fst).contains (clause m r)) = true :=
    by simpa only [reducedOK, Bool.and_eq_true] using hk
  obtain ⟨hput,hget⟩ := both
  rw [modularPair_iff hd hr hw hf hp]
  constructor
  · rintro ⟨hs',c,hc,hh⟩
    have hm : (x,y,c) ∈ wraps rs :=
      List.mem_filter.mpr ⟨hc,decide_eq_true hs'⟩
    have hcheck := List.all_eq_true.mp hget _ hm
    simp only [Bool.or_eq_true] at hcheck
    rcases hcheck with hkeep | hmiss
    · exact ⟨c,by simpa using hkeep,(fires_clause dn _).mpr hh⟩
    · have hm' : clause m (x,y,c) ∈ certs.map Prod.fst := by simpa using hmiss
      exact (refutes domain avoid ht hm' ((fires_clause domain _).mpr hh)).elim
  · rintro ⟨c,hc,hh⟩
    have ht := List.all_eq_true.mp hput _ hc
    have hm : (x,y,c) ∈ wraps rs := by simpa using ht
    obtain ⟨hm,hs'⟩ := List.mem_filter.mp hm
    exact ⟨of_decide_eq_true hs',c,hm,(fires_clause dn _).mp hh⟩

end ClassicalSchur.Locked545.ModularModel
