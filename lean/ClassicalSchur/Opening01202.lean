/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClassicalSchur.Opening01202Cert
import ClassicalSchur.UnitFeasibility545

/-!
# Sharp prefix lengths for three openings of unit images

We require a proper source in one of the 23 patterns up to colour permutation.
Only the indicated prefix of the image must be proper. The head is tested by
pairwise equalities, which are invariant under any global colour permutation.

The examples come from the 2026-12-26 S6 start-policy audit, family evidence
`opening/images.json`. Both the examples and all upper bounds are checked here.
-/

namespace ClassicalSchur.Locked545

open ImageCheck

namespace OpeningCheck

private theorem clash_false {f : Nat → Nat} {n m a b c : Nat} {w : Nat → Fin 6}
    (hm : Known m w) (hp : SchurColoring n (w ∘ f))
    (ht : clash f n m a b c = true) : False := by
  simp only [clash, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hab⟩, hc⟩, h₁⟩, h₂⟩, h₃⟩ := ht
  have e₁ := hm _ _ hc h₁
  have e₂ := hm _ _ hc h₂
  have e₃ := hm _ _ hc h₃
  exact hp a b ha hb hab (Fin.ext (e₁.trans e₂.symm)) (Fin.ext (e₃.trans e₁.symm))

private theorem verify_false {p : List Nat} {n u m : Nat} {w : Nat → Fin 6} {t : Refutation}
    (hm : Known m w) (hs : SchurColoring 545 w) (hp : SchurColoring n (unitImage u w))
    (ho : HasOpening p (unitImage u w)) (ht : verify p n u m t = true) : False := by
  induction t generalizing m with
  | source a b c => exact clash_false (f := id) hm hs ht
  | image a b c => exact clash_false (f := fun i => u * i % 546) hm hp ht
  | head i j c d =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨hi, hj⟩, hc⟩, hd⟩, h₁⟩, h₂⟩, hne⟩ := ht
    apply hne
    rw [← hm _ _ hc h₁, ← hm _ _ hd h₂, Fin.val_inj]
    exact ho i j hi hj
  | branch x _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 =>
    simp only [verify, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := ht
    rcases hm.cases_addPin x with h|h|h|h|h|h
    · exact ih0 h h0
    · exact ih1 h h1
    · exact ih2 h h2
    · exact ih3 h h3
    · exact ih4 h h4
    · exact ih5 h h5

private theorem verifyRow_lookup {p : List Nat} {n m u : Nat}
    {us : List Nat} {ts : List Refutation} (h : verifyRow p n m us ts = true)
    (hu : u ∈ us) : ∃ t, verify p n u m t = true := by
  induction us generalizing ts with
  | nil => simp at hu
  | cons v vs ih =>
    cases ts with
    | nil => simp [verifyRow] at h
    | cons t ts =>
      simp only [verifyRow, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨t, h.1⟩
      · exact ih h.2 hu

theorem no_prefix {p : List Nat} {n u : Nat} {w : Nat → Fin 6}
    (h : ∀ K ∈ cores, Refuted p n K) (hw : InPatterns w) (hs : SchurColoring 545 w)
    (hu : u.Coprime 546) (ho : HasOpening p (unitImage u w)) :
    ¬ SchurColoring n (unitImage u w) := by
  intro hp
  have hr : u % 546 ∈ units := by
    refine mem_units.mpr ⟨Nat.mod_lt _ (by decide), ?_⟩
    change (u % 546).gcd 546 = 1
    rw [← Nat.gcd_rec 546 u, Nat.gcd_comm]
    exact hu
  have he : unitImage (u % 546) w = unitImage u w := by
    funext i
    exact congrArg w (Nat.mod_mul_mod u i 546)
  rw [← he] at hp ho
  obtain ⟨K, hK, π, hπ⟩ := hw
  obtain ⟨ts, ht⟩ := h K hK
  obtain ⟨t, hv⟩ := verifyRow_lookup ht hr
  refine verify_false (known_pinMask hπ) (hs.comp_perm π) (hp.comp_perm π) ?_ hv
  intro i j hi hj
  exact π.injective.eq_iff.trans (ho i j hi hj)

end OpeningCheck

open OpeningCheck

theorem no_unitImage_01202 {u : Nat} {w : Nat → Fin 6}
    (hw : InPatterns w) (hs : SchurColoring 545 w) (hu : u.Coprime 546)
    (ho : HasOpening [0, 1, 2, 0, 2] (unitImage u w)) :
    ¬ SchurColoring 519 (unitImage u w) :=
  no_prefix all01202 hw hs hu ho

theorem no_unitImage_01021 {u : Nat} {w : Nat → Fin 6}
    (hw : InPatterns w) (hs : SchurColoring 545 w) (hu : u.Coprime 546)
    (ho : HasOpening [0, 1, 0, 2, 1] (unitImage u w)) :
    ¬ SchurColoring 542 (unitImage u w) :=
  no_prefix all01021 hw hs hu ho

theorem no_unitImage_01230 {u : Nat} {w : Nat → Fin 6}
    (hw : InPatterns w) (hs : SchurColoring 545 w) (hu : u.Coprime 546)
    (ho : HasOpening [0, 1, 2, 3, 0] (unitImage u w)) :
    ¬ SchurColoring 541 (unitImage u w) :=
  no_prefix all01230 hw hs hu ho

/-- Achievable lengths starting with p, allowing the rest of the image to fail. -/
def croppedLengths (p : List Nat) : Set Nat :=
  {n | p.length ≤ n ∧ n ≤ 545 ∧ ∃ u : Nat, ∃ w : Nat → Fin 6,
    InPatterns w ∧ SchurColoring 545 w ∧ u.Coprime 546 ∧
    HasOpening p (unitImage u w) ∧ SchurColoring n (unitImage u w)}

private theorem greatest_of_refuted {p : List Nat} {n : Nat}
    (hl : n ∈ croppedLengths p) (hu : ∀ K ∈ cores, Refuted p (n + 1) K) :
    IsGreatest (croppedLengths p) n := by
  refine ⟨hl, ?_⟩
  rintro m ⟨_, _, u, w, hw, hs, hc, ho, hp⟩
  by_contra! h
  exact no_prefix hu hw hs hc ho (hp.mono h)

/-- Check a candidate mask by testing every site in the prefix and excluding
overlaps with its own colour class translated by the site. -/
private def validMask (n m : Nat) (w : Nat → Fin 6) : Bool :=
  (List.range n).all fun i =>
    let s := colourSites m (w (i + 1))
    s.testBit (i + 1) && (s &&& (s <<< (i + 1))) == 0

private theorem validMask_sound {n m : Nat} {w : Nat → Fin 6}
    (h : validMask n m w = true) : SchurColoring n w := by
  have spec (i : Nat) (hi : 0 < i) (hin : i ≤ n) :
      (colourSites m (w i)).testBit i = true ∧
      (colourSites m (w i) &&& (colourSites m (w i) <<< i)) = 0 := by
    have he := List.all_eq_true.mp h (i - 1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel hi, Bool.and_eq_true, beq_iff_eq] using he
  intro x y hx hy hxy h₁ h₂
  have hit := (spec (x + y) (by omega) hxy).1
  have shifted := (spec y hy (by omega)).1
  rw [h₂] at hit
  rw [← h₁] at shifted
  have bad := congrArg (fun k : Nat => k.testBit (x + y)) (spec x hx (by omega)).2
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left,
    hit, shifted, Nat.zero_testBit, show x + y ≥ x by omega, decide_true,
    Bool.true_and] at bad
  cases bad

private def matchesHead (p : List Nat) (w : Nat → Fin 6) : Bool :=
  (List.range p.length).all fun i =>
    (List.range p.length).all fun j => decide (w (i + 1) = w (j + 1) ↔ p[i]? = p[j]?)

private theorem matchesHead_sound {p : List Nat} {w : Nat → Fin 6}
    (h : matchesHead p w = true) : HasOpening p w := by
  intro i j hi hj
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))

private theorem attained {p : List Nat} {n : Nat} (K : List Nat) (u code : Nat)
    (hn : p.length ≤ n ∧ n ≤ 545) (hK : K ∈ cores) (hu : u.Coprime 546)
    (hf : checkFixed (readWord code) 1 K = true) (hs : checkProper (readWord code) = true)
    (ho : matchesHead p (unitImage u (readWord code)) = true)
    (hp : validMask n (colourBlocks (unitImage u (readWord code)) n)
      (unitImage u (readWord code)) = true) :
    n ∈ croppedLengths p :=
  ⟨hn.1, hn.2, u, readWord code, ⟨K, hK, Equiv.refl _, checkFixed_sound hf⟩,
    checkProper_sound hs, hu, matchesHead_sound ho, validMask_sound hp⟩

-- Each positive source site i occupies bits 3i through 3i + 2 in the example.

private def witness01202 : Nat :=
  0x14886ca6dca451252288290db0cb84886424430129961b409152048a502db2d1969a88b4d44565b6da2203111218886cb6dd28416a420b520cb68a068450342281ad962c40c962064a502db2c1a8994d44ca6a65b2d222909114848865b45d28232c4118da8cb8a385052c2823594d960a40d0520682932d96a9b0954d84aa436db614b210a59084d865ba422852114290ca6cb095a204ad10235b6cb60a86405422029b6d974154da0aa6d85b2db211a090950484d865a2443013218098cb0db068828364151b1b68b60a440

theorem greatest_unitImage_01202 :
    IsGreatest (croppedLengths [0, 1, 2, 0, 2]) 518 := by
  refine greatest_of_refuted ?_ all01202
  apply attained ((cores[2]?).getD []) 199 witness01202 <;> decide +kernel

private def witness01021 : Nat :=
  0x14890e0481229168b45a254a0a0a44871a409108883809150b6cb6db43b5504884441c04848406204361a160a45a2d0e824242025021b8d030281c0d864521516d2acadc6812140e06c121a0a17014dbad5b69aa87436090d050b80a6dc6a19094c36eb15da82b6d0eb6c344c86271b6888cc4130486ed62aa6db138db44466209824362311024215ba4236d15034161b1188842138d821122048122b168b41a250986c10a1102409118501809155ac5b6db2da150488c280c04849c609488a22548b45a2d06830242304a440

theorem greatest_unitImage_01021 :
    IsGreatest (croppedLengths [0, 1, 0, 2, 1]) 541 := by
  refine greatest_of_refuted ?_ all01021
  apply attained ((cores[1]?).getD []) 517 witness01021 <;> decide +kernel

private def witness01230 : Nat :=
  0x14890e0484229168b45a0d4a0a0a44871a409108883809150b6cb68b6ba1504884441c04848406204371a160a45a2d0e824242025021b8d030281c0d864321516d2adad86812140e06c121a0a17014dbad5b69aad7436090d050b80a6dc6a19094c36eb16da82b6d0eb6e344c86271b6888cc4130486ed76aa6db130db44466209824362311024215ba4236d15034161b1188842138d821122048122b168b41a2509c6c10a1102409118501809155aedb2db2da950488c280c04849c609488a22548b5da2d0683024e304a440

theorem greatest_unitImage_01230 :
    IsGreatest (croppedLengths [0, 1, 2, 3, 0]) 540 := by
  refine greatest_of_refuted ?_ all01230
  apply attained ((cores[0]?).getD []) 109 witness01230 <;> decide +kernel

end ClassicalSchur.Locked545
