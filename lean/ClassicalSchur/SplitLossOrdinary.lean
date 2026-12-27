import ClassicalSchur.ModularModel545Search

/-! A small ordinary-triple consistency test for forced colour literals. -/

namespace ClassicalSchur.SplitLoss

open ClassicalSchur.Locked545.ModularModel

/-- Test a pair for direct clashes and forced ordinary Schur triples.
The positive and upper bounds keep the test sound even for arbitrary literals
outside the interval. -/
def pairOK (m : List Nat) (a : Clause) (p q : Literal) : Bool :=
  let (i,c) := p
  let (j,d) := q
  if i == j && c != d then false
  else if c == d && 0 < i && 0 < j then
    !(decide (i+j ≤ 545) && (a.contains (i+j,c) || (content m (i+j) == [c]))) &&
    !(decide (j < i ∧ i ≤ 545) && (content m (i-j) == [c]))
  else true

def consistent (m : List Nat) (a : Clause) : Bool :=
  a.all fun p => a.all fun q => pairOK m a p q

theorem consistent_of_fires {m : List Nat} {a : Clause} {w : Nat → Fin 6}
    (hd : domainAssignment m w) (hp : SchurColoring 545 w)
    (ha : fires (fun i => (w i).val) a) : consistent m a = true := by
  apply List.all_eq_true.mpr
  intro ⟨i,c⟩ hi
  apply List.all_eq_true.mpr
  intro ⟨j,d⟩ hj
  have hwi : (w i).val = c := ha (i,c) hi
  have hwj : (w j).val = d := ha (j,d) hj
  have noClash : ¬ (i = j ∧ c ≠ d) := by
    rintro ⟨rfl, hne⟩
    exact hne (hwi.symm.trans hwj)
  have noSum (hcol : c = d) (hposi : 0 < i) (hposj : 0 < j)
      (hbound : i+j ≤ 545) :
      ¬ ((i+j,c) ∈ a ∨ content m (i+j) = [c]) := by
    intro hs
    have hsum : (w (i+j)).val = c := by
      rcases hs with hs | hs
      · exact ha (i+j,c) hs
      · have hm := hd (i+j)
        rw [hs] at hm
        simpa using hm
    exact hp i j hposi hposj hbound (Fin.ext (hwi.trans (hcol.trans hwj.symm)))
      (Fin.ext (hsum.trans hwi.symm))
  have noDiff (hcol : c = d) (hposj : 0 < j) (hji : j < i)
      (hibound : i ≤ 545) : content m (i-j) ≠ [c] := by
    intro hs
    have hm := hd (i-j)
    rw [hs] at hm
    have hdiff : (w (i-j)).val = c := by simpa using hm
    have hsum : i-j+j = i := by omega
    apply hp (i-j) j (by omega) hposj (by omega)
      (Fin.ext (hdiff.trans (hcol.trans hwj.symm)))
    apply Fin.ext
    simpa [hsum] using hwi.trans hdiff.symm
  unfold pairOK
  dsimp only
  have hcl : (i == j && c != d) = false := by
    by_cases h : i = j
    · have he : c = d := not_ne_iff.mp (fun hne => noClash ⟨h,hne⟩)
      simp [h,he]
    · simp [h]
  rw [hcl]
  simp only [Bool.false_eq_true, ite_false]
  by_cases h : c = d ∧ 0 < i ∧ 0 < j
  · rcases h with ⟨hcol,hposi,hposj⟩
    simp only [hcol, beq_self_eq_true, decide_eq_true hposi, decide_eq_true hposj,
      Bool.true_and, ite_true]
    simp only [Bool.and_eq_true]
    constructor
    · by_cases hb : i+j ≤ 545
      · have hn := noSum hcol hposi hposj hb
        have hl : (i+j,c) ∉ a := fun hh => hn (Or.inl hh)
        have hm : content m (i+j) ≠ [c] := fun hh => hn (Or.inr hh)
        simp [hb, ← hcol, hl, hm]
      · simp [hb]
    · by_cases hb : j < i ∧ i ≤ 545
      · have hm := noDiff hcol hposj hb.1 hb.2
        simp [hb, ← hcol, hm]
      · simp [hb]
  · have hcond : (c == d && decide (0 < i) && decide (0 < j)) = false := by
      by_cases hcd : c = d
      · by_cases hi : 0 < i
        · have hj : ¬ 0 < j := fun hj => h ⟨hcd,hi,hj⟩
          simp [hcd,hi,hj]
        · simp [hi]
      · simp [hcd]
    simp [hcond]

end ClassicalSchur.SplitLoss
