import ClassicalSchur.Basic

/-!
Single-hole blockers. The old class `A` lives below the hole `n`.
A partial class `S` agrees with it below `n`, leaves the hole blank,
and has no occupied sites beyond `n + H`.
-/
namespace ClassicalSchur.SingleHole

/-- The possible offsets from an old colour class whose future site has no
old same-colour pair representation. -/
def BlockerOffset (A : Set ℕ) (n H x : ℕ) : Prop :=
  x ∈ A ∧ x ≤ H ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ≠ n + x

/-- A class can take the hole when it has no old pair summing to the hole. -/
def HoleLegal (A : Set ℕ) (n : ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a + b ≠ n

/-- A class of a proper partial continuation with the hole left blank. -/
def PartialClass (A S : Set ℕ) (n H : ℕ) : Prop :=
  SumFree S ∧
  (∀ x, x ∈ A ↔ x ∈ S ∧ 0 < x ∧ x < n) ∧
  (∀ x ∈ S, 0 < x ∧ x ≤ n + H ∧ x ≠ n)

/-- Adding the hole fails exactly when a future member has an eligible
old offset. Doubles are included, and the strict horizon excludes `n+n`. -/
theorem insert_hole_blocked_iff {A S : Set ℕ} {n H : ℕ}
    (hH : H < n) (hS : PartialClass A S n H) (hlegal : HoleLegal A n) :
    ¬ SumFree (insert n S) ↔ ∃ x, BlockerOffset A n H x ∧ n + x ∈ S := by
  classical
  obtain ⟨hfree, hprefix, hbound⟩ := hS
  constructor
  · intro hbad
    have bad : ∃ a, a ∈ insert n S ∧ ∃ b, b ∈ insert n S ∧ a+b ∈ insert n S := by
      change ¬ (∀ a ∈ insert n S, ∀ b ∈ insert n S, a+b ∉ insert n S) at hbad
      push Not at hbad
      exact hbad
    obtain ⟨a, ha, b, hb, hab⟩ := bad
    simp only [Set.mem_insert_iff] at ha hb hab
    rcases ha with ha | ha <;> rcases hb with hb | hb
    all_goals try subst a
    all_goals try subst b
    · rcases hab with h | h
      · omega
      · have := hbound _ h
        omega
    · rcases hab with h | h
      · have := hbound _ hb
        omega
      · have hbnd := hbound _ hb
        have hfutureBound := hbound _ h
        have hxlt : b < n := by omega
        have bx : b ∈ A := (hprefix b).2 ⟨hb, hbnd.1, hxlt⟩
        refine ⟨b, ⟨bx, by omega, ?_⟩, h⟩
        intro u hu v hv huv
        exact hfree u ((hprefix u).1 hu).1 v ((hprefix v).1 hv).1 (huv ▸ h)
    · rcases hab with h | h
      · have := hbound _ ha
        omega
      · have habnd := hbound _ ha
        have hfutureBound := hbound _ h
        have hxlt : a < n := by omega
        have ax : a ∈ A := (hprefix a).2 ⟨ha, habnd.1, hxlt⟩
        refine ⟨a, ⟨ax, by omega, ?_⟩, by simpa [Nat.add_comm] using h⟩
        intro u hu v hv huv
        apply hfree u ((hprefix u).1 hu).1 v ((hprefix v).1 hv).1
        simpa [huv, Nat.add_comm] using h
    · rcases hab with h | h
      · have habnd := hbound _ ha
        have hbbnd := hbound _ hb
        have haA : a ∈ A := (hprefix a).2 ⟨ha, habnd.1, by omega⟩
        have hbA : b ∈ A := (hprefix b).2 ⟨hb, hbbnd.1, by omega⟩
        exact False.elim (hlegal a haA b hbA h)
      · exact False.elim (hfree a ha b hb h)
  · rintro ⟨x, hx, hfuture⟩ hfree'
    have hxS := ((hprefix x).1 hx.1).1
    exact hfree' n (Set.mem_insert n S) x (Set.mem_insert_of_mem n hxS)
      (Set.mem_insert_of_mem n hfuture)

/-- Offsets from a proper old class may be realized simultaneously, with
all other future positions blank. This is a per-colour statement: applying
it to each disjoint colour class gives the joint partial continuation. -/
theorem realize_offsets_sumFree {A T : Set ℕ} {n H : ℕ}
    (hH : H < n) (hA : SumFree A)
    (hAbound : ∀ x ∈ A, 0 < x ∧ x < n)
    (hT : ∀ x ∈ T, BlockerOffset A n H x) :
    SumFree (A ∪ {z | ∃ x ∈ T, z = n + x}) := by
  intro a ha b hb
  simp only [Set.mem_union, Set.mem_ofPred_eq] at ha hb ⊢
  intro hsum
  rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
  · rcases hsum with h | ⟨z, hz, heq⟩
    · exact hA a ha b hb h
    · exact (hT z hz).2.2 a ha b hb heq
  · rcases hsum with h | ⟨z, hz, heq⟩
    · have hbound := hAbound _ h
      have hx := hT y hy
      have haBound := hAbound _ ha
      omega
    · have hyA := (hT y hy).1
      have hzA := (hT z hz).1
      have h := hA a ha y hyA
      apply h
      have : a+y=z := by omega
      simpa [this] using hzA
  · rcases hsum with h | ⟨z, hz, heq⟩
    · have hbound := hAbound _ h
      have hx := hT x hx
      have hbBound := hAbound _ hb
      omega
    · have hxA := (hT x hx).1
      have hzA := (hT z hz).1
      have h := hA x hxA b hb
      apply h
      have : x+b=z := by omega
      simpa [this] using hzA
  · rcases hsum with h | ⟨z, hz, heq⟩
    · have hbound := hAbound _ h
      have hx := hT x hx
      have hy := hT y hy
      have hxb := hAbound _ hx.1
      have hyb := hAbound _ hy.1
      omega
    · have hx := hT x hx
      have hy := hT y hy
      have hz := hT z hz
      have hxb := hAbound _ hx.1
      have hyb := hAbound _ hy.1
      have hzle : z ≤ H := hz.2.1
      omega

/-- The independent offset choices for all colours yield disjoint proper
classes, provided the prefix classes are disjoint. Each future site gets at
most one label and every unselected site remains blank. -/
theorem realize_offsets_joint {C : Type*} {A T : C → Set ℕ} {n H : ℕ}
    (hH : H < n) (hA : ∀ c, SumFree (A c))
    (hAbound : ∀ c (x : ℕ), x ∈ A c → 0 < x ∧ x < n)
    (hdisjoint : ∀ c d, c ≠ d → Disjoint (A c) (A d))
    (hT : ∀ c (x : ℕ), x ∈ T c → BlockerOffset (A c) n H x) :
    (∀ c, SumFree (A c ∪ {z | ∃ x ∈ T c, z = n + x})) ∧
    (∀ c d, c ≠ d → Disjoint (A c ∪ {z | ∃ x ∈ T c, z = n + x})
      (A d ∪ {z | ∃ x ∈ T d, z = n + x})) := by
  constructor
  · intro c
    exact realize_offsets_sumFree hH (hA c) (hAbound c) (hT c)
  · intro c d hcd
    apply Set.disjoint_left.mpr
    intro z hc hd
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hc hd
    rcases hc with hc | ⟨x, hx, hxz⟩ <;> rcases hd with hd | ⟨y, hy, hyz⟩
    · exact Set.disjoint_left.mp (hdisjoint c d hcd) hc hd
    · have hb := hAbound c z hc
      have hp := hAbound d y (hT d y hy).1
      omega
    · have hb := hAbound d z hd
      have hp := hAbound c x (hT c x hx).1
      omega
    · have heq : x = y := by omega
      subst y
      exact Set.disjoint_left.mp (hdisjoint c d hcd) (hT c x hx).1 (hT d x hy).1

/-- Prefix residues not represented by a modular sum of two prefix sites. -/
def SafeResidue (A : Set ℕ) (n x : ℕ) : Prop :=
  x ∈ A ∧ ∀ a ∈ A, ∀ b ∈ A, (a+b) % n ≠ x

/-- For an ordinary proper prefix, the modular residue test removes
exactly the old-pair representations of `n+x`. -/
theorem safeResidue_iff_no_wrapped_pair {A : Set ℕ} {n x : ℕ}
    (hA : SumFree A) (hbound : ∀ x ∈ A, 0 < x ∧ x < n) (hx : x ∈ A) :
    SafeResidue A n x ↔ ∀ a ∈ A, ∀ b ∈ A, a+b ≠ n+x := by
  have hxbound := hbound x hx
  constructor
  · intro hr a ha b hb hs
    apply hr.2 a ha b hb
    rw [hs, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hxbound.2]
  · intro h
    refine ⟨hx, ?_⟩
    intro a ha b hb hm
    have habound := hbound a ha
    have hbbound := hbound b hb
    by_cases hlt : a+b < n
    · have heq : a+b = x := by simpa [Nat.mod_eq_of_lt hlt] using hm
      apply hA a ha b hb
      simpa [heq] using hx
    · have hge : n ≤ a+b := by omega
      have hsmall : a+b-n < n := by omega
      have heq : a+b-n = x := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsmall] at hm
        exact hm
      apply h a ha b hb
      omega

/-- Repeat the retained residues after the first block, leaving multiples
of `n` blank. This partial class is sum-free at every horizon. -/
theorem repeat_safeResidues_sumFree {A : Set ℕ} {n : ℕ}
    (hA : SumFree A) :
    SumFree {x | 0 < x ∧ (if x < n then x ∈ A else SafeResidue A n (x % n))} := by
  intro a ha b hb hab
  change 0 < a ∧ (if a < n then a ∈ A else SafeResidue A n (a % n)) at ha
  change 0 < b ∧ (if b < n then b ∈ A else SafeResidue A n (b % n)) at hb
  change 0 < a+b ∧ (if a+b < n then a+b ∈ A else SafeResidue A n ((a+b) % n)) at hab
  have haResidue : a % n ∈ A := by
    by_cases h : a < n
    · simpa [h, Nat.mod_eq_of_lt h] using ha.2
    · exact (by simpa [h] using ha.2 : SafeResidue A n (a % n)).1
  have hbResidue : b % n ∈ A := by
    by_cases h : b < n
    · simpa [h, Nat.mod_eq_of_lt h] using hb.2
    · exact (by simpa [h] using hb.2 : SafeResidue A n (b % n)).1
  by_cases hs : a+b < n
  · have haA : a ∈ A := by simpa [show a < n by omega] using ha.2
    have hbA : b ∈ A := by simpa [show b < n by omega] using hb.2
    exact hA a haA b hbA (by simpa [hs] using hab.2)
  · have hr : SafeResidue A n ((a+b) % n) := by simpa [hs] using hab.2
    apply hr.2 (a % n) haResidue (b % n) hbResidue
    simp [Nat.add_mod]

/-- Repeating every colour's safe residues keeps the classes disjoint.
Together with `repeat_safeResidues_sumFree`, this gives a proper partial
colouring in every block, including when some prefix classes are empty. -/
theorem repeat_safeResidues_pairwise {C : Type*} {A : C → Set ℕ} {n : ℕ}
    (hdisjoint : ∀ c d, c ≠ d → Disjoint (A c) (A d)) :
    ∀ c d, c ≠ d →
      Disjoint {x | 0 < x ∧ (if x < n then x ∈ A c else SafeResidue (A c) n (x % n))}
        {x | 0 < x ∧ (if x < n then x ∈ A d else SafeResidue (A d) n (x % n))} := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  intro x hc hd
  change 0 < x ∧ (if x < n then x ∈ A c else SafeResidue (A c) n (x % n)) at hc
  change 0 < x ∧ (if x < n then x ∈ A d else SafeResidue (A d) n (x % n)) at hd
  by_cases hx : x < n
  · exact Set.disjoint_left.mp (hdisjoint c d hcd) (by simpa [hx] using hc.2)
      (by simpa [hx] using hd.2)
  · have hcr : SafeResidue (A c) n (x % n) := by simpa [hx] using hc.2
    have hdr : SafeResidue (A d) n (x % n) := by simpa [hx] using hd.2
    exact Set.disjoint_left.mp (hdisjoint c d hcd) hcr.1 hdr.1

/-- At the full horizon `n-1`, the modularly safe residues are exactly
the eligible single-hole blocker offsets. -/
theorem safeResidue_iff_blockerOffset {A : Set ℕ} {n x : ℕ}
    (hA : SumFree A) (hbound : ∀ x ∈ A, 0 < x ∧ x < n) (hx : x ∈ A) :
    SafeResidue A n x ↔ BlockerOffset A n (n-1) x := by
  have hxbound := hbound x hx
  rw [safeResidue_iff_no_wrapped_pair hA hbound hx]
  constructor
  · intro h
    exact ⟨hx, by omega, h⟩
  · intro h
    exact h.2.2

/-- At any shorter horizon, intersect the safe residues with `x ≤ H`. -/
theorem blockerOffset_iff_safeResidue {A : Set ℕ} {n H x : ℕ}
    (hA : SumFree A) (hbound : ∀ x ∈ A, 0 < x ∧ x < n) :
    BlockerOffset A n H x ↔ SafeResidue A n x ∧ x ≤ H := by
  constructor
  · rintro ⟨hx, hxH, hpair⟩
    exact ⟨(safeResidue_iff_no_wrapped_pair hA hbound hx).2 hpair, hxH⟩
  · rintro ⟨hr, hxH⟩
    exact ⟨hr.1, hxH, (safeResidue_iff_no_wrapped_pair hA hbound hr.1).1 hr⟩

/-- A whole old class survives precisely when it has no modular
monochromatic sum, including repeated summands. -/
theorem all_safeResidues_iff_modular {A : Set ℕ} {n : ℕ} :
    (∀ x ∈ A, SafeResidue A n x) ↔
      ∀ a ∈ A, ∀ b ∈ A, (a+b) % n ∉ A := by
  constructor
  · intro hall a ha b hb hsum
    exact (hall _ hsum).2 a ha b hb rfl
  · intro h x hx
    refine ⟨hx, ?_⟩
    intro a ha b hb heq
    apply h a ha b hb
    simpa [heq] using hx

/-- Keeping all safe residues makes a proper second block. -/
theorem safeResidue_second_copy_sumFree {A : Set ℕ} {n : ℕ}
    (hn : 0 < n) (hA : SumFree A) (hbound : ∀ x ∈ A, 0 < x ∧ x < n) :
    SumFree (A ∪ {z | ∃ x ∈ {x | SafeResidue A n x}, z = n+x}) := by
  apply realize_offsets_sumFree (show n - 1 < n by omega) hA hbound
  intro x hx
  exact (safeResidue_iff_blockerOffset hA hbound hx.1).1 hx

/-- Any proper fixed-label second copy can retain only safe residues. -/
theorem second_copy_subset_safeResidue {A T : Set ℕ} {n : ℕ}
    (hA : SumFree A) (hbound : ∀ x ∈ A, 0 < x ∧ x < n)
    (hT : T ⊆ A)
    (hfree : SumFree (A ∪ {z | ∃ x ∈ T, z = n+x})) :
    T ⊆ {x | SafeResidue A n x} := by
  intro x hx
  have hxA := hT hx
  apply (safeResidue_iff_no_wrapped_pair hA hbound hxA).2
  intro a ha b hb hab
  apply hfree a (Or.inl ha) b (Or.inl hb)
  exact Or.inr ⟨x, hx, hab⟩

end ClassicalSchur.SingleHole

#print axioms ClassicalSchur.SingleHole.insert_hole_blocked_iff
#print axioms ClassicalSchur.SingleHole.realize_offsets_sumFree
#print axioms ClassicalSchur.SingleHole.realize_offsets_joint

#print axioms ClassicalSchur.SingleHole.safeResidue_iff_no_wrapped_pair
#print axioms ClassicalSchur.SingleHole.repeat_safeResidues_sumFree
#print axioms ClassicalSchur.SingleHole.second_copy_subset_safeResidue

#print axioms ClassicalSchur.SingleHole.safeResidue_iff_blockerOffset
#print axioms ClassicalSchur.SingleHole.safeResidue_second_copy_sumFree

#print axioms ClassicalSchur.SingleHole.blockerOffset_iff_safeResidue
#print axioms ClassicalSchur.SingleHole.all_safeResidues_iff_modular

#print axioms ClassicalSchur.SingleHole.repeat_safeResidues_pairwise
