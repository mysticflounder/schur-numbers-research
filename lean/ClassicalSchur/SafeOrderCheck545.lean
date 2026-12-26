/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.FrozenPins545
import ClassicalSchur.UnitFeasibility545
import ClassicalSchur.SafeOrder
import ClassicalSchur.SafeOrderData545

/-!
# Checking safe orders at length 545

Read an elimination order backwards, once per colour. The forward and
reflected bitsets cover the pins of the colour and all still later sites
whose direct lists contain it. At a site selecting the colour, check
three intersections for a double, a difference, or a sum.
-/

namespace ClassicalSchur.Locked545.SafeCheck

open LockedCore ImageCheck Finset

private abbrev Masks := ℕ × ℕ

private def addSite (i : ℕ) (m : Masks) : Masks :=
  (m.1 ||| (1 <<< i), m.2 ||| (1 <<< (546 - i)))

private def masks (xs : List ℕ) : Masks :=
  xs.foldr addSite (0, 0)

private def digit (p i : ℕ) := (p >>> (3 * (i - 1))) % 8

private def initial (K : List ℕ) (d : Fin 6) : Masks :=
  masks ((List.range' 1 545).filter fun i => digit (pack K) i == d.val)

private def clearAt (m : Masks) (i : ℕ) : Bool :=
  !(m.1.testBit (2 * i)) && (m.1 &&& (m.1 >>> i) == 0) &&
    (m.1 &&& (m.2 >>> (546 - i)) == 0)

private def scan (K : List ℕ) (w : ℕ → Fin 6) (d : Fin 6) : List ℕ → Bool × Masks
  | [] => (true, initial K d)
  | i :: xs =>
    let r := scan K w d xs
    (r.1 && (w i != d || clearAt r.2 i),
     if sourceBlocked K d i then r.2 else addSite i r.2)

private def coversFree (K xs : List ℕ) : Bool :=
  let m := (masks xs).1
  (List.range' 1 545).all fun i => digit (pack K) i < 6 || m.testBit i

/-- The packed word is checked as a proper completion independently
of the verification of the order. -/
def check (K : List ℕ) (record : ℕ × List ℕ) : Bool :=
  let w := readWord record.1
  checkFixed w 1 K && checkProper w && coversFree K record.2 &&
    (List.finRange 6).all fun d => (scan K w d record.2).1

private def checkAll : List (List ℕ) → List (ℕ × List ℕ) → Bool
  | [], [] => true
  | K :: ks, r :: rs => check K r && decide (r.2.length ≤ 122) && checkAll ks rs
  | _, _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
private theorem verified : checkAll cores certificates = true := by decide +kernel

private def Marked (m : Masks) (i : ℕ) : Prop :=
  m.1.testBit i = true ∧ m.2.testBit (546 - i) = true

private theorem mark_add {m : Masks} {i j : ℕ} (h : i = j ∨ Marked m i) :
    Marked (addSite j m) i := by
  rcases h with rfl | h
  · simp [Marked, addSite, Nat.testBit_or, Nat.one_shiftLeft]
  · simp [Marked, addSite, Nat.testBit_or, h.1, h.2]

private theorem mark_of_mem {xs : List ℕ} {i : ℕ} (hi : i ∈ xs) : Marked (masks xs) i := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    apply mark_add
    exact (List.mem_cons.mp hi).imp_right ih

private theorem mem_of_mark {xs : List ℕ} {i : ℕ} (hi : (masks xs).1.testBit i = true) :
    i ∈ xs := by
  induction xs with
  | nil => simp [masks] at hi
  | cons j xs ih =>
    change ((masks xs).1 ||| (1 <<< j)).testBit i = true at hi
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · simp [h]

private theorem overlap {a b k j : ℕ} (he : a &&& (b >>> k) = 0)
    (ha : a.testBit j = true) (hb : b.testBit (k + j) = true) : False := by
  have hm : (a &&& (b >>> k)).testBit j = true := by
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, Nat.add_comm]
      using And.intro ha hb
  simp [he] at hm

/-- If all the other sites are marked, a triple would fail the bit test.
When the two summands coincide, the sum test can use the same bit twice. -/
private theorem clearAt_sound {m : Masks} {x y i : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 545)
    (hi : i ∈ ({x, y, x + y} : Finset ℕ)) (h : clearAt m i = true)
    (hall : ∀ j ∈ ({x, y, x + y} : Finset ℕ), j ≠ i → Marked m j) : False := by
  simp only [clearAt, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have hz := hall (x + y) (by simp)
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with hi | hi | hi <;> subst i
  · by_cases he : y = x
    · have ht := (hz (by omega)).1
      rw [he, ← two_mul] at ht
      exact Bool.noConfusion (h.1.1.symm.trans ht)
    · exact overlap h.1.2 (hall y (by simp) he).1 (hz (by omega)).1
  · by_cases he : x = y
    · have ht := (hz (by omega)).1
      rw [he, ← two_mul] at ht
      exact Bool.noConfusion (h.1.1.symm.trans ht)
    · apply overlap h.1.2 (hall x (by simp) he).1
      rw [Nat.add_comm]
      exact (hz (by omega)).1
  · apply overlap h.2 (hall x (by simp) (by omega)).1
    rw [show 546 - (x + y) + x = 546 - y by omega]
    exact (hall y (by simp) (by omega)).2

variable {K xs : List ℕ} {w : ℕ → Fin 6} {d : Fin 6} {i : ℕ}

private theorem free_mem (hk : K ∈ cores) (hc : coversFree K xs = true)
    (hi : i ∈ Icc 1 545) (hp : i ∉ fixedPins K) : i ∈ xs := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  have ha := List.all_eq_true.mp hc i (List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ha
  refine mem_of_mark (ha.resolve_left fun hd => hp (mem_filter.mpr ⟨hi, ?_⟩))
  rw [packed_fixed_digit hk hl hu, Option.getD_some]
  exact hd

private theorem scan_marks (hk : K ∈ cores) (hw : Completes K w)
    (hi : i ∈ Icc 1 545) (hl : Listed 545 (fixedPins K) w i d)
    (hm : i ∈ fixedPins K ∨ i ∈ xs) : Marked (scan K w d xs).2 i := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
  induction xs with
  | nil =>
    have hp := hm.resolve_right (by simp)
    obtain ⟨_, hc⟩ := mem_filter.mp hp
    have he := packed_fixed_digit hk hlo hhi
    rw [he, Option.getD_some] at hc
    apply mark_of_mem
    refine List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩, beq_iff_eq.mpr ?_⟩
    exact (hw i _ hlo hhi he hc).symm.trans (congrArg Fin.val (hl.1 hp).symm)
  | cons j ys ih =>
    rw [scan]
    by_cases hprev : i ∈ fixedPins K ∨ i ∈ ys
    · have h := ih hprev
      dsimp only
      split
      · exact h
      · exact mark_add (.inr h)
    · have hp : i ∉ fixedPins K := fun h => hprev (.inl h)
      have he := (List.mem_cons.mp (hm.resolve_left hp)).resolve_right fun h => hprev (.inr h)
      subst j
      have hb : sourceBlocked K d i ≠ true :=
        fun h => hl.2 hp (sourceBlocked_blocks hk hw hlo hhi h)
      dsimp only
      rw [ite_eq_right hb]
      exact mark_add (.inl rfl)

/-- At the first occurrence of a site, the scan has already seen all
later sites. Repetitions would only enlarge the sets being tested. -/
private theorem scan_safe (hk : K ∈ cores) (hw : Completes K w)
    (hs : (scan K w d xs).1 = true) (hi : i ∈ xs) (hd : w i = d) :
    ∃ m, clearAt m i = true ∧ ∀ j ∈ Icc 1 545, Listed 545 (fixedPins K) w j d →
      (j ∈ fixedPins K ∨ j ∈ xs ∧ xs.idxOf i < xs.idxOf j) → Marked m j := by
  induction xs with
  | nil => simp at hi
  | cons a ys ih =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hs
    by_cases hai : a = i
    · subst a
      refine ⟨_, hs.2.resolve_left (fun hne => hne hd), fun j hj hl hpos => ?_⟩
      refine scan_marks hk hw hj hl (hpos.imp_right fun h => ?_)
      exact (List.mem_cons.mp h.1).resolve_left (fun e => by rw [e] at h; exact lt_irrefl _ h.2)
    · obtain ⟨m, hm, hall⟩ := ih hs.1 ((List.mem_cons.mp hi).resolve_left (Ne.symm hai))
      refine ⟨m, hm, fun j hj hl hpos => hall j hj hl (hpos.imp_right fun h => ?_)⟩
      have haj : a ≠ j := by
        rintro rfl
        simpa using h.2
      refine ⟨(List.mem_cons.mp h.1).resolve_left haj.symm, ?_⟩
      simpa only [List.idxOf_cons_ne _ hai, List.idxOf_cons_ne _ haj,
        Nat.succ_lt_succ_iff] using h.2

private theorem pins_agree (hw : Completes K w) (i : ℕ) (hi : i ∈ fixedPins K) :
    w i = ⟨(K[i - 1]?).getD 6, (mem_filter.mp hi).2⟩ := by
  obtain ⟨hr, hc⟩ := mem_filter.mp hi
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hr
  apply Fin.ext
  change (w i).val = (K[i - 1]?).getD 6
  cases he : K[i - 1]? with
  | none => simp [he] at hc
  | some c => exact hw i c hlo hhi he (by simpa [he] using hc)

/-- Fixed-label agreement with one completion describes all completions. -/
theorem completes_iff {f : ℕ → Fin 6} (hw : Completes K w) :
    Completes K f ↔ ∀ i ∈ fixedPins K, f i = w i := by
  constructor
  · exact fun hf i hi => (pins_agree hf i hi).trans (pins_agree hw i hi).symm
  · intro ha i c hlo hhi he hc
    have hi : i ∈ fixedPins K := mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, by simpa [he] using hc⟩
    rw [ha i hi]
    exact hw i c hlo hhi he hc

/-- The hub and rank assignment obtained from a checked order. -/
theorem check_sound {r : ℕ × List ℕ} (hk : K ∈ cores) (hc : check K r = true) :
    let h := readWord r.1
    Completes K h ∧ SafeOrder 545 (fixedPins K) h h (fun i => r.2.idxOf i) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hc
  let h := readWord r.1
  have hw : Completes K h := checkFixed_sound hc.1.1.1
  have hp : SchurColoring 545 h := checkProper_sound hc.1.1.2
  have hcpl : Completion 545 (fixedPins K) h h := ⟨hp, fun _ _ => rfl⟩
  have hm {j : ℕ} := free_mem (i := j) hk hc.1.2
  refine ⟨hw, fun _ hi => (mem_filter.mp hi).1,
    fun x y hx hy hxy _ _ _ => hp x y hx hy hxy,
    fun i _ => hcpl.listed i, fun i hi hpi j _ _ he => (List.idxOf_inj (hm hi hpi)).mp he, ?_⟩
  intro x y hx hy hxy T hex
  have bound (j) (hj : j ∈ T) : j ∈ Icc 1 545 := by
    simp only [T, mem_insert, mem_singleton] at hj
    rw [mem_Icc]
    omega
  obtain ⟨a, ha, hpa⟩ := hex
  obtain ⟨i, hi, hmin⟩ := (T \ fixedPins K).exists_min_image (fun j => r.2.idxOf j)
    ⟨a, mem_sdiff.mpr ⟨ha, hpa⟩⟩
  obtain ⟨hit, hif⟩ := mem_sdiff.mp hi
  have hix := hm (bound i hit) hif
  refine ⟨i, hit, hif, fun j hj hfj => hmin j (mem_sdiff.mpr ⟨hj, hfj⟩), ?_⟩
  obtain ⟨m, hclear, hmarks⟩ := scan_safe hk hw (hc.2 (h i) (by simp)) hix rfl
  by_contra! hnone
  apply clearAt_sound hx hy hxy hit hclear
  intro j hj hji
  refine hmarks j (bound j hj) (hnone j hj hji) ?_
  by_cases hjp : j ∈ fixedPins K
  · exact .inl hjp
  · exact .inr ⟨hm (bound j hj) hjp, lt_of_le_of_ne (hmin j (mem_sdiff.mpr ⟨hj, hjp⟩))
      (fun he => hji ((List.idxOf_inj hix).mp he).symm)⟩

private theorem checkAll_mem {ks : List (List ℕ)} {rs : List (ℕ × List ℕ)}
    (h : checkAll ks rs = true) (hk : K ∈ ks) : ∃ r, check K r = true ∧ r.2.length ≤ 122 := by
  induction ks generalizing rs with
  | nil => simp at hk
  | cons k ks ih =>
    cases rs with
    | nil => simp [checkAll] at h
    | cons r rs =>
      simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hk with rfl | hm
      · exact ⟨r, h.1⟩
      · exact ih h.2 hm

/-- All catalogue masks have a locked safe order with at most 122
sites admitting more than one direct choice. -/
theorem safe_order (hk : K ∈ cores) :
    ∃ h rank, Completes K h ∧ SafeOrder 545 (fixedPins K) h h rank ∧
      Locked 545 (fixedPins K) h ∧ (flexible 545 (fixedPins K) h).card ≤ 122 := by
  classical
  obtain ⟨r, hc, hlen⟩ := checkAll_mem verified hk
  obtain ⟨hw, hs⟩ := check_sound hk hc
  refine ⟨_, _, hw, hs, cores_locked hk hw (Equiv.refl _), ?_⟩
  refine le_trans (card_le_card ?_) (r.2.toFinset_card_le.trans hlen)
  intro i hi
  obtain ⟨hr, c, d, h₁, h₂, hne⟩ := mem_filter.mp hi
  simp only [check, Bool.and_eq_true] at hc
  exact List.mem_toFinset.mpr (free_mem hk hc.1.2 hr (fun hp =>
    hne ((h₁.1 hp).trans (h₂.1 hp).symm)))

/-- Each catalogue mask gives a whole labelled component, with a
shortest labelled path to its hub from each proper completion. -/
theorem component (hk : K ∈ cores) :
    ∃ h, Completes K h ∧ SchurColoring 545 h ∧
      (∀ f, SchurColoring 545 f ∧ Completes K f ↔ ∃ d, EditPath 545 h f d) ∧
      (∀ f, SchurColoring 545 f → Completes K f →
        EditPath 545 f h (edits (Icc 1 545) f h).card) := by
  obtain ⟨h, _, hw, hs, hl, _⟩ := safe_order hk
  refine ⟨h, hw, hs.hub.1, fun f => ?_, fun f hp hf =>
    hs.path_to_hub ⟨hp, (completes_iff hw).mp hf⟩⟩
  rw [completes_iff hw, ← hs.component hl f]
  rfl

/-- With colour names forgotten, every catalogue mask again gives a
whole component. The permutation may vary from step to step. -/
theorem renamed_component (hk : K ∈ cores) :
    ∃ h, Completes K h ∧ SchurColoring 545 h ∧ ∀ f,
      SchurColoring 545 f ∧ (∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ f)) ↔
        Relation.ReflTransGen (RenamedMove 545 1) h f := by
  obtain ⟨h, _, hw, hs, hl, _⟩ := safe_order hk
  refine ⟨h, hw, hs.hub.1, fun f => ?_⟩
  rw [← hs.renamed_component hl f]
  exact and_congr_right fun _ => exists_congr fun _ => completes_iff hw

/-- The uniform bound for completions with the same pin labels. -/
theorem diameter (hk : K ∈ cores) {f g : ℕ → Fin 6}
    (hf : SchurColoring 545 f) (hfc : Completes K f)
    (hg : SchurColoring 545 g) (hgc : Completes K g) :
    ∃ d ≤ 243, EditPath 545 f g d := by
  obtain ⟨h, _, hw, hs, _, hm⟩ := safe_order hk
  obtain ⟨d, hd, hp⟩ := hs.diameter (f := f) (g := g)
    ⟨hf, (completes_iff hw).mp hfc⟩ ⟨hg, (completes_iff hw).mp hgc⟩
  exact ⟨d, by omega, hp⟩

end ClassicalSchur.Locked545.SafeCheck
