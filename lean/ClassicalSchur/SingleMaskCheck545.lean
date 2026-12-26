import ClassicalSchur.SingleMaskData545
import ClassicalSchur.UnitFeasibility545

/-!
# Two directions of the single-mask certificate

A forward tree checks ordinary sums in the image and forces a catalogue row.
For the converse a tree checks sums in the labelled family member itself.
Its target leaves exhibit the reference mask under an inverse multiplier.
Neither direction assumes that the other orientation is proper.
-/

namespace ClassicalSchur.Locked545.SingleMask

open ImageCheck

/-- Check every unit in order, and exclude target leaves outside the short list. -/
def checkPlacements (rows : List (Nat × Tree)) : Bool :=
  rows.map Prod.fst == units &&
    rows.all fun (u, t) => check u (pinMask mask) t && (!hasTarget t || viable.contains u)

theorem placement_tree {rows : List (Nat × Tree)} (h : checkPlacements rows = true)
    {u : ℕ} (hu : u ∈ units) :
    ∃ t, check u (pinMask mask) t = true ∧ (hasTarget t = true → u ∈ viable) := by
  simp only [checkPlacements, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1] at hu
  obtain ⟨⟨v, t⟩, hrow, rfl⟩ := List.mem_map.mp hu
  have ht := List.all_eq_true.mp h.2 _ hrow
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_true_eq] at ht
  exact ⟨t, ht.1, fun eq => ht.2.resolve_left (by simp [eq])⟩

/-- At a target leaf `v` is the inverse multiplier and `ρ` maps mask labels
to the colours at the source sites. Splits and clashes use source coordinates. -/
def checkReturn (u m : Nat) : Tree → Bool
  | .clash a b d => check 1 m (.clash a b d)
  | .target v ρ =>
      (v * u % 546 == 1) && checkPermDigits ((List.range 6).map (permDigit ρ)) &&
        checkPins v m ρ 1 mask
  | .branch i t0 t1 t2 t3 t4 t5 =>
      checkReturn u (addPin m i 0) t0 && checkReturn u (addPin m i 1) t1 &&
      checkReturn u (addPin m i 2) t2 && checkReturn u (addPin m i 3) t3 &&
      checkReturn u (addPin m i 4) t4 && checkReturn u (addPin m i 5) t5

def HasReturn (K : List Nat) : Prop :=
  ∃ u ∈ viable, ∃ t, checkReturn u (pinMask K) t = true

theorem viable_unit {u : ℕ} (h : u ∈ viable) : u ∈ units := by
  have hb : (viable.all fun a => units.contains a) = true := by decide +kernel
  simpa using List.all_eq_true.mp hb u h

/-- Properness on the prefix can be transported by pointwise equality there. -/
theorem proper_of_agree {w f : ℕ → Fin 6} (hw : SchurColoring 545 w)
    (h : ∀ i, i ≤ 545 → f i = w i) : SchurColoring 545 f := by
  intro a b ha hb hab
  rw [h a (by omega), h b (by omega), h (a + b) hab]
  exact hw a b ha hb hab

theorem checkReturn_sound {u m : ℕ} {t : Tree} {w : ℕ → Fin 6} (hu : u ∈ viable)
    (hm : Known m w) (hp : SchurColoring 545 w) (ht : checkReturn u m t = true) :
    ∃ π, Matches w u π := by
  induction t generalizing m with
  | clash a b d =>
    have h1 : SchurColoring 545 (unitImage 1 w) := by
      apply proper_of_agree hp
      intro i hi
      simp only [unitImage, one_mul, Nat.mod_eq_of_lt (by omega : i < 546)]
    exact (clash_false hm h1 (a := a) (b := b) (d := d) ht).elim
  | target v ρ =>
    simp only [checkReturn, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨π, hπ⟩ := checkPins_sound hm ht.1.2 ht.2
    refine ⟨π, ?_⟩
    intro i c hi hi' hk hc
    have hpos := unit_mul_mod_pos (mem_units.mp (viable_unit hu)).2 hi hi'
    have hval := hπ _ c hpos (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 546))) hk hc
    change (π (unitImage u (unitImage v w) i)).val = c at hval
    rwa [unitImage_inverse_apply ht.1.1 hi'] at hval
  | branch i t0 t1 t2 t3 t4 t5 ih0 ih1 ih2 ih3 ih4 ih5 =>
    simp only [checkReturn, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := ht
    rcases hm.cases_addPin i with h|h|h|h|h|h
    · exact ih0 h h0
    · exact ih1 h h1
    · exact ih2 h h2
    · exact ih3 h h3
    · exact ih4 h h4
    · exact ih5 h h5

end ClassicalSchur.Locked545.SingleMask
