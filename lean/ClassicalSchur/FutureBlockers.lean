/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules
import ClassicalSchur.Kneser
import ClassicalSchur.Midpoint
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Basic

/-!
# Future blockers of a single hole, safe upper-half switches, and Kneser mod-3 stability

Formalizes the general-`k` future-blocker lemmas from `coloring-model/future-blockers.md`
(memory `#TKTZYN`) together with their Cauchy–Davenport / Kneser `(n/4 → n/3)` stability
strengthening and `n = 1779` specialization.

Given a prefix colouring `c : ℕ → Fin k` on `[1, n - 1]`, a horizon `H < n`, and a colour
`col : Fin k` legal at `n` (`IsLegalAt c n col`, meaning `n ∉ A + A` for
`A = prefixClass c n col`), define

  `B = futureBlockers c n H col = {x ∈ A : x ≤ H ∧ n + x ∉ A + A}`.

Main results (all general in the palette size `k`, using standard Lean axioms only):

1. **Single-hole criterion & safe-move dominance (`single_hole_valid_iff`,
   `schurColoring_update_of_futureBlockers_empty`,
   `schurColoring_update_of_full_futureBlockers_empty`):**
   In any proper partial continuation on `[1, n + H]` (`H < n`) with `n` blank, assigning `col`
   at `n` is proper iff no `n + x` (`x ∈ B`) has colour `col`. Consequently, if `B = ∅`,
   recolouring `n` to `col` preserves every proper full continuation through `2n - 1`.
2. **Joint partial realization (`joint_partial_realization_proper`,
   `joint_partial_realization_blocks_hole`):**
   For any simultaneous choice of subsets `T d ⊆ futureBlockers c n H d` across colours `d`,
   assigning `d` to `n + T d` (leaving `n` and all other suffix sites blank) is proper; choosing
   one witness in `T d` for each legal colour `d` leaves `n` unfillable.
3. **Descending upper-half safe switches (`schurColoring_of_upper_safe_switches`,
   `eq_on_Icc_of_perm_of_first_half_surj`):**
   Simultaneous replacements at sites `n ∈ (L / 2, L]` by colours certified safe (`B = ∅` for
   `H = L - n`) against the *original* prefix preserve `SchurColoring L`, and distinct choices
   lie in distinct `S_k`-orbits whenever `[1, L / 2]` uses all `k` colours.
4. **Sharp elementary bound (`two_mul_prefixClass_add_futureBlockers_le`,
   `futureBlockers_card_le_div_three`):**
   Embedding `A` and `B` into `ZMod n` gives `Disjoint A (-A)` and
   `Disjoint (B - B) (A ∪ -A)`, hence `2 * #A + #B ≤ n` and `#B ≤ n / 3`.
5. **Cauchy–Davenport & Kneser `(n/4 → n/3)` stability (`two_mul_prefix_add_two_mul_futureBlockers_le_prime`,
   `kneser_futureBlockers_dichotomy`, `eq_mod3_coset_of_three_mul_card_eq`,
   `futureBlockers_1779_dichotomy`):**
   - For prime `p`, `2 * #A + 2 * #B ≤ p + 1` and `#B ≤ (p + 1) / 4`.
   - For general `n`, either `#B` obeys the `(n + h) / 4` non-mod-3 Kneser bound (yielding
     `#B ≤ 445` at `n = 1779 = 3 × 593`), or `3 ∣ n`, `A` contains no multiples of `3`, and `B`
     lies inside a single nonzero residue class modulo `3`.
   - Equality `3 * #B = n` holds iff `3 ∣ n`, `B = A`, and `A` is one complete nonzero residue
     class modulo `3` in `[1, n - 1]` (with all elements `≤ H`).
6. **Next-site blocker floor across the simultaneous upper-half safe-switch product
   (`card_lockedNextBlockers_le_blockerCount`, `exists_upperSafeSwitch_blockerCount_eq`,
   `exists_upperSafeSwitch_extension_iff`):**
   Across all `w'` in the simultaneous upper-half safe-switch product of a proper word `w` on
   `[1, L]`, `blockerCount w' (L + 1) col` is bounded below by `(lockedNextBlockers w L col).card`,
   that floor is attained for each fixed `col` by a proper switched word `w'`, and one-pass
   safe-switch unblocking of `L + 1` succeeds iff `∃ col, lockedNextBlockers w L col = ∅`.
-/

namespace ClassicalSchur.FutureBlockers

open ClassicalSchur Finset
open scoped Pointwise

/-! ### Part I: Prefix class, legality, future blockers, and partial colourings -/

/-- Positions in `[1, n - 1]` where `c` assigns colour `col`. -/
def prefixClass {k : ℕ} (c : ℕ → Fin k) (n : ℕ) (col : Fin k) : Finset ℕ :=
  (Icc 1 (n - 1)).filter fun x => c x = col

/-- Colour `col` is legal at site `n` given the prefix on `[1, n - 1]`: no pair in
`prefixClass c n col` (allowing repetition) sums to `n`. -/
def IsLegalAt {k : ℕ} (c : ℕ → Fin k) (n : ℕ) (col : Fin k) : Prop :=
  ∀ a ∈ prefixClass c n col, ∀ b ∈ prefixClass c n col, a + b ≠ n

/-- Future-blocker offsets `B = {x ∈ A : x ≤ H ∧ n + x ∉ A + A}` for colour `col` at site `n`
within horizon `H`. -/
def futureBlockers {k : ℕ} (c : ℕ → Fin k) (n H : ℕ) (col : Fin k) : Finset ℕ :=
  (prefixClass c n col).filter fun x =>
    x ≤ H ∧ ∀ a ∈ prefixClass c n col, ∀ b ∈ prefixClass c n col, a + b ≠ n + x

/-- A partial Schur colouring on `[1, L]`, where `none` represents an uncoloured (blank) site. -/
def PartialSchurColoring {k : ℕ} (L : ℕ) (p : ℕ → Option (Fin k)) : Prop :=
  ∀ x y, 0 < x → 0 < y → x + y ≤ L →
    ∀ col : Fin k, p x = some col → p y = some col → p (x + y) ≠ some col

theorem mem_prefixClass {k : ℕ} {c : ℕ → Fin k} {n : ℕ} {col : Fin k} {x : ℕ} :
    x ∈ prefixClass c n col ↔ 1 ≤ x ∧ x ≤ n - 1 ∧ c x = col := by
  simp [prefixClass, and_assoc]

theorem mem_futureBlockers {k : ℕ} {c : ℕ → Fin k} {n H : ℕ} {col : Fin k} {x : ℕ} :
    x ∈ futureBlockers c n H col ↔
      x ∈ prefixClass c n col ∧ x ≤ H ∧
        ∀ a ∈ prefixClass c n col, ∀ b ∈ prefixClass c n col, a + b ≠ n + x := by
  simp [futureBlockers]

theorem futureBlockers_subset_prefixClass {k : ℕ} (c : ℕ → Fin k) (n H : ℕ) (col : Fin k) :
    futureBlockers c n H col ⊆ prefixClass c n col :=
  filter_subset _ _

theorem futureBlockers_mono_horizon {k : ℕ} (c : ℕ → Fin k) (n : ℕ) {H₁ H₂ : ℕ}
    (hH : H₁ ≤ H₂) (col : Fin k) :
    futureBlockers c n H₁ col ⊆ futureBlockers c n H₂ col := by
  intro x hx
  rw [mem_futureBlockers] at hx ⊢
  exact ⟨hx.1, le_trans hx.2.1 hH, hx.2.2⟩

/-- When `n - 1 ≤ H`, the horizon filter `x ≤ H` is redundant, recovering the full-window set
`{x ∈ A : n + x ∉ A + A}`. -/
theorem futureBlockers_full_eq {k : ℕ} (c : ℕ → Fin k) (n H : ℕ) (hH : n - 1 ≤ H) (col : Fin k) :
    futureBlockers c n H col =
      (prefixClass c n col).filter
        (fun x => ∀ a ∈ prefixClass c n col, ∀ b ∈ prefixClass c n col, a + b ≠ n + x) := by
  ext x
  simp only [mem_futureBlockers, mem_filter, mem_prefixClass]
  constructor
  · rintro ⟨hx, -, hsum⟩
    exact ⟨hx, hsum⟩
  · rintro ⟨hx, hsum⟩
    exact ⟨hx, le_trans hx.2.1 hH, hsum⟩

theorem partialSchurColoring_some_iff {k : ℕ} {L : ℕ} {w : ℕ → Fin k} :
    PartialSchurColoring L (fun x => some (w x)) ↔ SchurColoring L w := by
  constructor
  · intro hp x y hx hy hxy hEq hsum
    exact hp x y hx hy hxy (w x) rfl (by simp [hEq]) (by simp [hsum])
  · intro hw x y hx hy hxy col hpx hpy hpz
    injection hpx with hwx
    injection hpy with hwy
    injection hpz with hwz
    exact hw x y hx hy hxy (hwx.trans hwy.symm) (hwz.trans hwx.symm)

theorem prefixClass_congr {k : ℕ} {c₁ c₂ : ℕ → Fin k} {n : ℕ}
    (h : ∀ x, 1 ≤ x → x < n → c₁ x = c₂ x) (col : Fin k) :
    prefixClass c₁ n col = prefixClass c₂ n col := by
  ext x
  simp only [mem_prefixClass]
  constructor
  · rintro ⟨hx1, hx2, hcx⟩
    exact ⟨hx1, hx2, (h x hx1 (by omega)).symm.trans hcx⟩
  · rintro ⟨hx1, hx2, hcx⟩
    exact ⟨hx1, hx2, (h x hx1 (by omega)).trans hcx⟩

theorem isLegalAt_congr {k : ℕ} {c₁ c₂ : ℕ → Fin k} {n : ℕ}
    (h : ∀ x, 1 ≤ x → x < n → c₁ x = c₂ x) (col : Fin k) :
    IsLegalAt c₁ n col ↔ IsLegalAt c₂ n col := by
  simp only [IsLegalAt, prefixClass_congr h col]

theorem futureBlockers_congr {k : ℕ} {c₁ c₂ : ℕ → Fin k} {n H : ℕ}
    (h : ∀ x, 1 ≤ x → x < n → c₁ x = c₂ x) (col : Fin k) :
    futureBlockers c₁ n H col = futureBlockers c₂ n H col := by
  simp only [futureBlockers, prefixClass_congr h col]

/-! ### Part II: Single-hole criterion, safe moves, and joint partial realization -/

/-- **Single-hole criterion**: given a partial continuation `p` on `[1, n + H]` (`0 < n`, `H < n`)
that agrees with `c` on `[1, n - 1]` and is proper when site `n` is blank, assigning a legal
colour `col` at site `n` is proper iff no `n + x` (`x ∈ futureBlockers c n H col`) has colour
`col` in `p`. -/
theorem single_hole_valid_iff {k : ℕ} {c : ℕ → Fin k} {p : ℕ → Option (Fin k)}
    {n H : ℕ} {col : Fin k}
    (hn : 0 < n) (hH : H < n)
    (hp_pref : ∀ x, 1 ≤ x → x < n → p x = some (c x))
    (hp_hole : PartialSchurColoring (n + H) (Function.update p n none))
    (hleg : IsLegalAt c n col) :
    PartialSchurColoring (n + H) (Function.update p n (some col)) ↔
      ∀ x ∈ futureBlockers c n H col, p (n + x) ≠ some col := by
  constructor
  · intro hvalid x hx hpnx
    obtain ⟨hxA, hxH, -⟩ := mem_futureBlockers.mp hx
    obtain ⟨hx1, hx2, hcx⟩ := mem_prefixClass.mp hxA
    have hxn : x ≠ n := by omega
    have hnx_ne : x + n ≠ n := by omega
    have h1 : Function.update p n (some col) x = some col := by
      rw [Function.update_of_ne hxn, hp_pref x hx1 (by omega), hcx]
    have h2 : Function.update p n (some col) n = some col := Function.update_self n (some col) p
    have h3 : Function.update p n (some col) (x + n) = some col := by
      rw [Function.update_of_ne hnx_ne, add_comm, hpnx]
    exact hvalid x n (by omega) hn (by omega) col h1 h2 h3
  · intro hno x y hx hy hxy d hux huy huz
    by_cases hxn : x = n
    · have hux' : Function.update p n (some col) n = some d := hxn ▸ hux
      rw [Function.update_self] at hux'
      injection hux' with hcol_d
      have hyn : y ≠ n := by omega
      have hy_le : y ≤ H := by omega
      have hy_lt : y < n := by omega
      rw [Function.update_of_ne hyn, hp_pref y (by omega) hy_lt] at huy
      injection huy with hcy
      rw [hxn, Function.update_of_ne (by omega)] at huz
      have hyA : y ∈ prefixClass c n col :=
        mem_prefixClass.mpr ⟨by omega, by omega, hcy.trans hcol_d.symm⟩
      have hyB : y ∈ futureBlockers c n H col := by
        refine mem_futureBlockers.mpr ⟨hyA, hy_le, ?_⟩
        intro a ha b hb hab
        obtain ⟨ha1, ha2, hca⟩ := mem_prefixClass.mp ha
        obtain ⟨hb1, hb2, hcb⟩ := mem_prefixClass.mp hb
        have hua : Function.update p n none a = some col := by
          rw [Function.update_of_ne (by omega), hp_pref a ha1 (by omega), hca]
        have hub : Function.update p n none b = some col := by
          rw [Function.update_of_ne (by omega), hp_pref b hb1 (by omega), hcb]
        have hus : Function.update p n none (a + b) = some col := by
          rw [hab, Function.update_of_ne (by omega), huz, hcol_d]
        exact hp_hole a b (by omega) (by omega) (by omega) col hua hub hus
      exact hno y hyB (by rwa [hcol_d])
    · by_cases hyn : y = n
      · have huy' : Function.update p n (some col) n = some d := hyn ▸ huy
        rw [Function.update_self] at huy'
        injection huy' with hcol_d
        have hx_le : x ≤ H := by omega
        have hx_lt : x < n := by omega
        rw [Function.update_of_ne hxn, hp_pref x (by omega) hx_lt] at hux
        injection hux with hcx
        rw [hyn, Function.update_of_ne (by omega)] at huz
        have hxA : x ∈ prefixClass c n col :=
          mem_prefixClass.mpr ⟨by omega, by omega, hcx.trans hcol_d.symm⟩
        have hxB : x ∈ futureBlockers c n H col := by
          refine mem_futureBlockers.mpr ⟨hxA, hx_le, ?_⟩
          intro a ha b hb hab
          obtain ⟨ha1, ha2, hca⟩ := mem_prefixClass.mp ha
          obtain ⟨hb1, hb2, hcb⟩ := mem_prefixClass.mp hb
          have hua : Function.update p n none a = some col := by
            rw [Function.update_of_ne (by omega), hp_pref a ha1 (by omega), hca]
          have hub : Function.update p n none b = some col := by
            rw [Function.update_of_ne (by omega), hp_pref b hb1 (by omega), hcb]
          have hus : Function.update p n none (a + b) = some col := by
            rw [hab, add_comm n x, Function.update_of_ne (by omega), huz, hcol_d]
          exact hp_hole a b (by omega) (by omega) (by omega) col hua hub hus
        rw [add_comm] at huz
        exact hno x hxB (by rwa [hcol_d])
      · by_cases hzn : x + y = n
        · rw [hzn, Function.update_self] at huz
          injection huz with hcol_d
          rw [Function.update_of_ne hxn, hp_pref x (by omega) (by omega)] at hux
          rw [Function.update_of_ne hyn, hp_pref y (by omega) (by omega)] at huy
          injection hux with hcx
          injection huy with hcy
          have hxA : x ∈ prefixClass c n col :=
            mem_prefixClass.mpr ⟨by omega, by omega, hcx.trans hcol_d.symm⟩
          have hyA : y ∈ prefixClass c n col :=
            mem_prefixClass.mpr ⟨by omega, by omega, hcy.trans hcol_d.symm⟩
          exact hleg x hxA y hyA hzn
        · rw [Function.update_of_ne hxn] at hux
          rw [Function.update_of_ne hyn] at huy
          rw [Function.update_of_ne hzn] at huz
          have hux' : Function.update p n none x = some d := by
            rw [Function.update_of_ne hxn]; exact hux
          have huy' : Function.update p n none y = some d := by
            rw [Function.update_of_ne hyn]; exact huy
          have huz' : Function.update p n none (x + y) = some d := by
            rw [Function.update_of_ne hzn]; exact huz
          exact hp_hole x y hx hy hxy d hux' huy' huz'

/-- **Safe-move continuation preservation**: in any proper word `w` on `[1, L]` with
`L ≤ 2 * n - 1` (`0 < n`), if colour `col` is legal at `n` and `futureBlockers w n (L - n) col = ∅`,
then recolouring position `n` to `col` keeps the entire word on `[1, L]` proper. -/
theorem schurColoring_update_of_futureBlockers_empty {k : ℕ} {w : ℕ → Fin k}
    {L n : ℕ} {col : Fin k}
    (hn : 0 < n) (hL : L ≤ 2 * n - 1) (hw : SchurColoring L w)
    (hleg : IsLegalAt w n col) (hB : futureBlockers w n (L - n) col = ∅) :
    SchurColoring L (Function.update w n col) := by
  by_cases hLn : n ≤ L
  · let p : ℕ → Option (Fin k) := fun z => some (w z)
    have hp_full : PartialSchurColoring L p := partialSchurColoring_some_iff.mpr hw
    have hp_hole : PartialSchurColoring (n + (L - n)) (Function.update p n none) := by
      have hEq : n + (L - n) = L := by omega
      rw [hEq]
      intro x y hx hy hxy d hux huy huz
      by_cases hxn : x = n
      · subst hxn; simp [Function.update_self] at hux
      · by_cases hyn : y = n
        · subst hyn; simp [Function.update_self] at huy
        · by_cases hzn : x + y = n
          · rw [hzn] at huz; simp [Function.update_self] at huz
          · rw [Function.update_of_ne hxn] at hux
            rw [Function.update_of_ne hyn] at huy
            rw [Function.update_of_ne hzn] at huz
            exact hp_full x y hx hy hxy d hux huy huz
    have hupd := (single_hole_valid_iff hn (H := L - n) (by omega)
      (fun x _ _ => rfl) hp_hole hleg).mpr (by simp [hB])
    have hEq : n + (L - n) = L := by omega
    rw [hEq] at hupd
    have hfun : Function.update p n (some col) = fun z => some (Function.update w n col z) := by
      ext z
      by_cases hz : z = n
      · subst hz; simp
      · simp [Function.update_of_ne hz, p]
    rw [hfun] at hupd
    exact partialSchurColoring_some_iff.mp hupd
  · intro x y hx hy hxy
    have hxn : x ≠ n := by omega
    have hyn : y ≠ n := by omega
    have hzn : x + y ≠ n := by omega
    simp only [Function.update_of_ne hxn, Function.update_of_ne hyn, Function.update_of_ne hzn]
    exact hw x y hx hy hxy

/-- Horizon-free form of **Safe moves**: if `{x ∈ A : n + x ∉ A + A} = ∅`, then choosing `col`
at `n` preserves every attainable proper continuation on `[1, L]` for any `L ≤ 2 * n - 1`. -/
theorem schurColoring_update_of_full_futureBlockers_empty {k : ℕ} {w : ℕ → Fin k}
    {L n : ℕ} {col : Fin k}
    (hn : 0 < n) (hL : L ≤ 2 * n - 1) (hw : SchurColoring L w)
    (hleg : IsLegalAt w n col) (hB : futureBlockers w n (n - 1) col = ∅) :
    SchurColoring L (Function.update w n col) := by
  apply schurColoring_update_of_futureBlockers_empty hn hL hw hleg
  apply subset_empty.mp
  rw [← hB]
  exact futureBlockers_mono_horizon w n (by omega) col

/-- Partial continuation that keeps `c` on `[1, n - 1]`, leaves `n` blank, and colours `n + x`
with `c x` whenever `x ∈ T (c x)` (`1 ≤ x ≤ H`), leaving all other positions blank. -/
def jointPartialRealization {k : ℕ} (c : ℕ → Fin k) (n H : ℕ)
    (T : Fin k → Finset ℕ) (z : ℕ) : Option (Fin k) :=
  if 1 ≤ z ∧ z < n then some (c z)
  else if n < z ∧ z ≤ n + H ∧ z - n ∈ T (c (z - n)) then some (c (z - n))
  else none

theorem jointPartialRealization_at_hole {k : ℕ} (c : ℕ → Fin k) (n H : ℕ)
    (T : Fin k → Finset ℕ) :
    jointPartialRealization c n H T n = none := by
  simp [jointPartialRealization]

theorem jointPartialRealization_at_offset {k : ℕ} {c : ℕ → Fin k} {n H : ℕ}
    {T : Fin k → Finset ℕ} {d : Fin k} {x : ℕ}
    (hT : T d ⊆ futureBlockers c n H d) (hx : x ∈ T d) :
    jointPartialRealization c n H T (n + x) = some d := by
  obtain ⟨hxA, hxH, -⟩ := mem_futureBlockers.mp (hT hx)
  obtain ⟨hx1, hx2, hcx⟩ := mem_prefixClass.mp hxA
  have hnot : ¬ (1 ≤ n + x ∧ n + x < n) := by omega
  have hhi : n < n + x ∧ n + x ≤ n + H ∧ (n + x) - n ∈ T (c ((n + x) - n)) := by
    refine ⟨by omega, by omega, ?_⟩
    simpa [hcx] using hx
  simp only [jointPartialRealization, ite_eq_right hnot, ite_eq_left hhi]
  simpa using hcx

/-- **Joint partial realization**: for any simultaneous choice of subsets
`T d ⊆ futureBlockers c n H d` (`0 < n`, `H < n`) over a proper prefix on `[1, n - 1]`,
`jointPartialRealization c n H T` is a proper partial colouring of `[1, n + H]`. -/
theorem joint_partial_realization_proper {k : ℕ} {c : ℕ → Fin k} {n H : ℕ}
    {T : Fin k → Finset ℕ}
    (hn : 0 < n) (hH : H < n) (hc : SchurColoring (n - 1) c)
    (hT : ∀ d, T d ⊆ futureBlockers c n H d) :
    PartialSchurColoring (n + H) (jointPartialRealization c n H T) := by
  intro u v hu hv huv d hpu hpv hpuv
  let p := jointPartialRealization c n H T
  change p u = some d at hpu
  change p v = some d at hpv
  change p (u + v) = some d at hpuv
  have extract (z : ℕ) (hz : p z = some d) :
      (1 ≤ z ∧ z < n ∧ c z = d) ∨
        (n < z ∧ z ≤ n + H ∧ z - n ∈ T d ∧ c (z - n) = d) := by
    dsimp only [p, jointPartialRealization] at hz
    split_ifs at hz with h1 h2
    · injection hz with hcd
      exact Or.inl ⟨h1.1, h1.2, hcd⟩
    · injection hz with hcd
      refine Or.inr ⟨h2.1, h2.2.1, ?_, hcd⟩
      simpa [hcd] using h2.2.2
  rcases extract u hpu with ⟨hu1, hu2, hcu⟩ | ⟨hu1, hu2, huT, hcu⟩ <;>
  rcases extract v hpv with ⟨hv1, hv2, hcv⟩ | ⟨hv1, hv2, hvT, hcv⟩
  · -- Both summands in prefix `[1, n - 1]`
    rcases extract (u + v) hpuv with ⟨huv1, huv2, hcuv⟩ | ⟨huv1, huv2, huvT, hcuv⟩
    · exact hc u v hu hv (by omega) (hcu.trans hcv.symm) (hcuv.trans hcu.symm)
    · obtain ⟨-, -, hno⟩ := mem_futureBlockers.mp (hT d huvT)
      have huA : u ∈ prefixClass c n d := mem_prefixClass.mpr ⟨hu1, by omega, hcu⟩
      have hvA : v ∈ prefixClass c n d := mem_prefixClass.mpr ⟨hv1, by omega, hcv⟩
      exact hno u huA v hvA (by omega)
  · -- `u < n` and `v > n`
    rcases extract (u + v) hpuv with ⟨_, huv2, _⟩ | ⟨huv1, huv2, huvT, hcuv⟩
    · omega
    · obtain ⟨hvA, -, -⟩ := mem_futureBlockers.mp (hT d hvT)
      obtain ⟨hv_1, hv_2, -⟩ := mem_prefixClass.mp hvA
      obtain ⟨huvA, -, -⟩ := mem_futureBlockers.mp (hT d huvT)
      obtain ⟨_, huv_2, -⟩ := mem_prefixClass.mp huvA
      have heq : u + (v - n) = (u + v) - n := by omega
      apply hc u (v - n) hu (by omega) (by omega) (hcu.trans hcv.symm)
      rw [heq]
      exact hcuv.trans hcu.symm
  · -- `u > n` and `v < n`
    rcases extract (u + v) hpuv with ⟨_, huv2, _⟩ | ⟨huv1, huv2, huvT, hcuv⟩
    · omega
    · obtain ⟨huA, -, -⟩ := mem_futureBlockers.mp (hT d huT)
      obtain ⟨hu_1, hu_2, -⟩ := mem_prefixClass.mp huA
      obtain ⟨huvA, -, -⟩ := mem_futureBlockers.mp (hT d huvT)
      obtain ⟨_, huv_2, -⟩ := mem_prefixClass.mp huvA
      have heq : (u - n) + v = (u + v) - n := by omega
      apply hc (u - n) v (by omega) hv (by omega) (hcu.trans hcv.symm)
      rw [heq]
      exact hcuv.trans hcu.symm
  · -- Both `u > n` and `v > n`: impossible since `u + v ≤ n + H < 2n`
    omega

/-- Choosing at least one offset in `T d ⊆ futureBlockers c n H d` for every legal colour `d`
leaves hole `n` unfillable by any colour in `Fin k`. -/
theorem joint_partial_realization_blocks_hole {k : ℕ} {c : ℕ → Fin k} {n H : ℕ}
    {T : Fin k → Finset ℕ}
    (hn : 0 < n) (hH : H < n) (hc : SchurColoring (n - 1) c)
    (hT : ∀ d, T d ⊆ futureBlockers c n H d)
    (hne : ∀ d, IsLegalAt c n d → (T d).Nonempty) :
    ∀ col : Fin k,
      ¬ PartialSchurColoring (n + H)
          (Function.update (jointPartialRealization c n H T) n (some col)) := by
  intro col hvalid
  let p := jointPartialRealization c n H T
  by_cases hleg : IsLegalAt c n col
  · obtain ⟨x, hx⟩ := hne col hleg
    have hp_pref : ∀ y, 1 ≤ y → y < n → p y = some (c y) := by
      intro y hy1 hy2
      simp [p, jointPartialRealization, hy1, hy2]
    have hp_upd_none : Function.update p n none = p := by
      ext z
      by_cases hz : z = n
      · subst hz; simp [p, jointPartialRealization_at_hole]
      · simp [Function.update_of_ne hz]
    have hp_hole : PartialSchurColoring (n + H) (Function.update p n none) := by
      rw [hp_upd_none]
      exact joint_partial_realization_proper hn hH hc hT
    have hall := (single_hole_valid_iff hn hH hp_pref hp_hole hleg).mp hvalid
    exact hall x (hT col hx) (jointPartialRealization_at_offset (hT col) hx)
  · dsimp only [IsLegalAt] at hleg
    push Not at hleg
    obtain ⟨a, ha, b, hb, hab⟩ := hleg
    obtain ⟨ha1, ha2, hca⟩ := mem_prefixClass.mp ha
    obtain ⟨hb1, hb2, hcb⟩ := mem_prefixClass.mp hb
    have hua : Function.update p n (some col) a = some col := by
      rw [Function.update_of_ne (by omega)]
      simp [p, jointPartialRealization, ha1, show a < n by omega, hca]
    have hub : Function.update p n (some col) b = some col := by
      rw [Function.update_of_ne (by omega)]
      simp [p, jointPartialRealization, hb1, show b < n by omega, hcb]
    have hus : Function.update p n (some col) (a + b) = some col := by
      rw [hab, Function.update_self]
    exact hvalid a b (by omega) (by omega) (by omega) col hua hub hus

/-! ### Part III: Simultaneous descending upper-half safe switches -/

/-- **Independent upper-half safe switches**: in any proper full word `w` on `[1, L]`, if `w'`
agrees with `w` on `[1, L / 2]` and at every `n ∈ (L / 2, L]` either keeps `w n` or picks a
colour `w' n` that is legal and safe (`futureBlockers w n (L - n) (w' n) = ∅`) against the
*original* word `w`, then `w'` is also a proper Schur colouring of `[1, L]`. -/
theorem schurColoring_of_upper_safe_switches {k : ℕ} {w w' : ℕ → Fin k} {L : ℕ}
    (hw : SchurColoring L w)
    (hlow : ∀ x, 1 ≤ x → x ≤ L / 2 → w' x = w x)
    (hup : ∀ n, L / 2 < n → n ≤ L →
      w' n = w n ∨ (IsLegalAt w n (w' n) ∧ futureBlockers w n (L - n) (w' n) = ∅)) :
    SchurColoring L w' := by
  let step : ℕ → ℕ → Fin k := fun m x => if L - m < x ∧ x ≤ L then w' x else w x
  have hstep : ∀ m ≤ L - L / 2, SchurColoring L (step m) := by
    intro m
    induction m with
    | zero =>
      intro _ x y hx hy hxy
      have h1 : step 0 x = w x := by dsimp [step]; split_ifs <;> omega
      have h2 : step 0 y = w y := by dsimp [step]; split_ifs <;> omega
      have h3 : step 0 (x + y) = w (x + y) := by dsimp [step]; split_ifs <;> omega
      rw [h1, h2, h3]
      exact hw x y hx hy hxy
    | succ m ih =>
      intro hm
      have hprev : SchurColoring L (step m) := ih (by omega)
      let n := L - m
      have hn_gt : L / 2 < n := by omega
      have hn_le : n ≤ L := by omega
      have hpref : ∀ x, 1 ≤ x → x < n → step m x = w x := by
        intro x _ hxn
        dsimp [step]
        rw [ite_eq_right (by omega)]
      have hfun_eq : ∀ x, 1 ≤ x → x ≤ L →
          step (m + 1) x = Function.update (step m) n (w' n) x := by
        intro x _ hxL
        by_cases hxn : x = n
        · subst hxn
          rw [Function.update_self]
          dsimp [step, n]
          rw [ite_eq_left (by omega)]
        · rw [Function.update_of_ne hxn]
          dsimp [step]
          by_cases hgt : L - m < x
          · rw [ite_eq_left ⟨by omega, hxL⟩, ite_eq_left ⟨hgt, hxL⟩]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rcases hup n hn_gt hn_le with hsame | ⟨hleg, hB⟩
      · intro x y hx hy hxy
        have hupd_id : Function.update (step m) n (w' n) = step m := by
          ext z
          by_cases hz : z = n
          · subst hz
            rw [Function.update_self, hsame]
            dsimp [step, n]
            rw [ite_eq_right (by omega)]
          · rw [Function.update_of_ne hz]
        rw [hfun_eq x hx (by omega), hfun_eq y hy (by omega),
          hfun_eq (x + y) (by omega) hxy, hupd_id]
        exact hprev x y hx hy hxy
      · have hleg_m : IsLegalAt (step m) n (w' n) :=
          (isLegalAt_congr hpref (w' n)).mpr hleg
        have hB_m : futureBlockers (step m) n (L - n) (w' n) = ∅ := by
          rw [futureBlockers_congr hpref (w' n)]
          exact hB
        have hupd : SchurColoring L (Function.update (step m) n (w' n)) :=
          schurColoring_update_of_futureBlockers_empty (by omega) (by omega) hprev hleg_m hB_m
        intro x y hx hy hxy
        rw [hfun_eq x hx (by omega), hfun_eq y hy (by omega),
          hfun_eq (x + y) (by omega) hxy]
        exact hupd x y hx hy hxy
  have hfinal := hstep (L - L / 2) le_rfl
  have heq : ∀ x, 1 ≤ x → x ≤ L → step (L - L / 2) x = w' x := by
    intro x hx1 hxL
    dsimp [step]
    by_cases hgt : L / 2 < x
    · rw [ite_eq_left ⟨by omega, hxL⟩]
    · rw [ite_eq_right (by omega)]
      exact (hlow x hx1 (by omega)).symm
  intro x y hx hy hxy
  rw [← heq x hx (by omega), ← heq y hy (by omega), ← heq (x + y) (by omega) hxy]
  exact hfinal x y hx hy hxy

/-- If the fixed first half `[1, L / 2]` uses all `k` colour labels, no non-identity colour
permutation can merge two distinct upper-half switch outcomes. -/
theorem eq_on_Icc_of_perm_of_first_half_surj {k : ℕ} {w w₁ w₂ : ℕ → Fin k} {L : ℕ}
    (hsurj : ∀ d : Fin k, ∃ x, 1 ≤ x ∧ x ≤ L / 2 ∧ w x = d)
    (hw₁ : ∀ x, 1 ≤ x → x ≤ L / 2 → w₁ x = w x)
    (hw₂ : ∀ x, 1 ≤ x → x ≤ L / 2 → w₂ x = w x)
    (σ : Equiv.Perm (Fin k))
    (hperm : ∀ x, 1 ≤ x → x ≤ L → σ (w₁ x) = w₂ x) :
    ∀ x, 1 ≤ x → x ≤ L → w₁ x = w₂ x := by
  have hσ : ∀ d : Fin k, σ d = d := by
    intro d
    obtain ⟨x, hx1, hx2, hwx⟩ := hsurj d
    have hxL : x ≤ L := by omega
    have h1 := hw₁ x hx1 hx2
    have h2 := hw₂ x hx1 hx2
    have hp := hperm x hx1 hxL
    rw [h1, h2, hwx] at hp
    exact hp
  intro x hx1 hxL
  have hp := hperm x hx1 hxL
  rwa [hσ (w₁ x)] at hp

/-! ### Part IV: Cyclic difference embedding in `ZMod n` and sharp `2|A| + |B| ≤ n` bound -/

/-- Image of `prefixClass c n col` in `ZMod n`. -/
def resA {k : ℕ} (c : ℕ → Fin k) (n : ℕ) (col : Fin k) : Finset (ZMod n) :=
  (prefixClass c n col).image fun x : ℕ => (x : ZMod n)

/-- Image of `futureBlockers c n H col` in `ZMod n`. -/
def resB {k : ℕ} (c : ℕ → Fin k) (n H : ℕ) (col : Fin k) : Finset (ZMod n) :=
  (futureBlockers c n H col).image fun x : ℕ => (x : ZMod n)

private theorem natCast_injOn_Icc (n : ℕ) [NeZero n] :
    Set.InjOn (fun x : ℕ => (x : ZMod n)) (Icc 1 (n - 1) : Set ℕ) := by
  intro x hx y hy hEq
  rw [mem_coe, mem_Icc] at hx hy
  have hval := congrArg ZMod.val hEq
  dsimp only at hval
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval

theorem card_resA {k : ℕ} (c : ℕ → Fin k) (n : ℕ) [NeZero n] (col : Fin k) :
    (resA c n col).card = (prefixClass c n col).card := by
  apply card_image_of_injOn
  exact (natCast_injOn_Icc n).mono (coe_subset.mpr (filter_subset _ _))

theorem card_resB {k : ℕ} (c : ℕ → Fin k) (n H : ℕ) [NeZero n] (col : Fin k) :
    (resB c n H col).card = (futureBlockers c n H col).card := by
  apply card_image_of_injOn
  exact (natCast_injOn_Icc n).mono
    (coe_subset.mpr ((futureBlockers_subset_prefixClass c n H col).trans (filter_subset _ _)))

theorem resB_subset_resA {k : ℕ} (c : ℕ → Fin k) (n H : ℕ) (col : Fin k) :
    resB c n H col ⊆ resA c n col :=
  image_subset_image (futureBlockers_subset_prefixClass c n H col)

theorem zero_notMem_resA {k : ℕ} (c : ℕ → Fin k) (n : ℕ) [NeZero n] (col : Fin k) :
    (0 : ZMod n) ∉ resA c n col := by
  intro h0
  obtain ⟨x, hx, hEq⟩ := mem_image.mp h0
  obtain ⟨hx1, hx2, -⟩ := mem_prefixClass.mp hx
  have hval := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

/-- Legality at `n` (`n ∉ A + A`) makes `resA` and `-resA` disjoint in `ZMod n`. -/
theorem disjoint_resA_neg_resA {k : ℕ} {c : ℕ → Fin k} {n : ℕ} [NeZero n] {col : Fin k}
    (hleg : IsLegalAt c n col) :
    Disjoint (resA c n col) (-(resA c n col)) := by
  rw [disjoint_left]
  intro z hz hnz
  have hnz' : -z ∈ resA c n col := by simpa using hnz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  obtain ⟨b, hb, hbEq⟩ := mem_image.mp hnz'
  obtain ⟨ha1, ha2, -⟩ := mem_prefixClass.mp ha
  obtain ⟨hb1, hb2, -⟩ := mem_prefixClass.mp hb
  have hsum_cast : ((a + b : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, hbEq, add_neg_cancel]
  have hdvd : n ∣ a + b := (ZMod.natCast_eq_zero_iff (a + b) n).mp hsum_cast
  rcases hdvd with ⟨q, hq⟩
  have hn_pos : 0 < n := NeZero.pos n
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq; omega
    · exact hpos
  have hq_lt2 : q < 2 := by
    by_contra hge2
    have hmul : n * 2 ≤ n * q := Nat.mul_le_mul_left n (by omega)
    omega
  have hq1 : q = 1 := by omega
  rw [hq1, mul_one] at hq
  exact hleg a ha b hb hq

theorem card_resA_union_neg {k : ℕ} {c : ℕ → Fin k} {n : ℕ} [NeZero n] {col : Fin k}
    (hleg : IsLegalAt c n col) :
    (resA c n col ∪ -(resA c n col)).card = 2 * (prefixClass c n col).card := by
  rw [card_union_of_disjoint (disjoint_resA_neg_resA hleg), card_neg, card_resA, two_mul]

/-- **Modular difference synthesis**: for an ordinary Schur colouring of `[1, n - 1]`, the cyclic
difference set `resB - resB` in `ZMod n` avoids both `resA` and `-resA`. -/
theorem disjoint_sub_resB_resA {k : ℕ} {c : ℕ → Fin k} {n H : ℕ} [NeZero n] {col : Fin k}
    (hc : SchurColoring (n - 1) c) :
    Disjoint (resB c n H col - resB c n H col) (resA c n col ∪ -(resA c n col)) := by
  rw [disjoint_left]
  intro z hz hA
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hz
  obtain ⟨x, hxB, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hyB, rfl⟩ := mem_image.mp hv
  obtain ⟨hxA, -, hxsum⟩ := mem_futureBlockers.mp hxB
  obtain ⟨hyA, -, hysum⟩ := mem_futureBlockers.mp hyB
  obtain ⟨hx1, hx2, hcx⟩ := mem_prefixClass.mp hxA
  obtain ⟨hy1, hy2, hcy⟩ := mem_prefixClass.mp hyA
  have hn_pos : 0 < n := NeZero.pos n
  -- Helper for `y < x`: neither `(x - y : ZMod n)` nor `-(x - y : ZMod n)` lies in `resA`
  have step_gt : ∀ {x y : ℕ},
      1 ≤ x → x ≤ n - 1 → c x = col →
      1 ≤ y → y ≤ n - 1 → c y = col →
      (∀ a ∈ prefixClass c n col, ∀ b ∈ prefixClass c n col, a + b ≠ n + y) →
      y < x →
      ((x : ZMod n) - (y : ZMod n)) ∉ resA c n col ∧
        -((x : ZMod n) - (y : ZMod n)) ∉ resA c n col := by
    intro x' y' hx1' hx2' hcx' hy1' hy2' hcy' hysum' hlt
    constructor
    · intro hmem
      obtain ⟨a, ha, haEq⟩ := mem_image.mp hmem
      obtain ⟨ha1, ha2, hca⟩ := mem_prefixClass.mp ha
      have hcast : ((x' - y' : ℕ) : ZMod n) = (x' : ZMod n) - (y' : ZMod n) :=
        Nat.cast_sub hlt.le
      rw [← hcast] at haEq
      have ha_eq : a = x' - y' :=
        natCast_injOn_Icc n (by simp [ha1, ha2]) (by simp; omega) haEq
      have hadd : a + y' = x' := by omega
      apply hc a y' (by omega) (by omega) (by omega) (hca.trans hcy'.symm)
      rw [hadd, hcx', hca]
    · intro hmem
      obtain ⟨a, ha, haEq⟩ := mem_image.mp hmem
      obtain ⟨ha1, ha2, _⟩ := mem_prefixClass.mp ha
      have hcast : ((n - (x' - y') : ℕ) : ZMod n) = -((x' : ZMod n) - (y' : ZMod n)) := by
        have hsub1 : ((n - (x' - y') : ℕ) : ZMod n) = (n : ZMod n) - ((x' - y' : ℕ) : ZMod n) :=
          Nat.cast_sub (by omega)
        rw [hsub1, ZMod.natCast_self, zero_sub, Nat.cast_sub hlt.le]
      rw [← hcast] at haEq
      have ha_eq : a = n - (x' - y') :=
        natCast_injOn_Icc n (by simp [ha1, ha2]) (by simp; omega) haEq
      have hx'A : x' ∈ prefixClass c n col := mem_prefixClass.mpr ⟨hx1', hx2', hcx'⟩
      exact hysum' a ha x' hx'A (by omega)
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hpair := step_gt hx1 hx2 hcx hy1 hy2 hcy hysum hlt
    rw [mem_union] at hA
    rcases hA with hA1 | hA2
    · exact hpair.1 hA1
    · exact hpair.2 (by simpa using hA2)
  · rw [sub_self, mem_union] at hA
    rcases hA with h0 | h0
    · exact zero_notMem_resA c n col h0
    · exact zero_notMem_resA c n col (by simpa using h0)
  · have hpair := step_gt hy1 hy2 hcy hx1 hx2 hcx hxsum hgt
    rw [mem_union] at hA
    rcases hA with hA1 | hA2
    · apply hpair.2
      simpa [neg_sub] using hA1
    · apply hpair.1
      have : -((x : ZMod n) - (y : ZMod n)) ∈ resA c n col := by simpa using hA2
      simpa [neg_sub] using this

/-- **Sharp elementary future-blocker inequality**: `2 * |A| + |B| ≤ n`. -/
theorem two_mul_prefixClass_add_futureBlockers_le {k : ℕ} {c : ℕ → Fin k} {n H : ℕ} {col : Fin k}
    (hn : 0 < n) (hc : SchurColoring (n - 1) c) (hleg : IsLegalAt c n col) :
    2 * (prefixClass c n col).card + (futureBlockers c n H col).card ≤ n := by
  have : NeZero n := ⟨by omega⟩
  have hdis := disjoint_sub_resB_resA (H := H) (col := col) hc
  have hcardA := card_resA_union_neg hleg
  by_cases hB : (resB c n H col).Nonempty
  · obtain ⟨b₀, hb₀⟩ := hB
    have hinj : ((resB c n H col).image fun x => x - b₀) ⊆ resB c n H col - resB c n H col := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      exact mem_sub.mpr ⟨x, hx, b₀, hb₀, rfl⟩
    have hB_le : (futureBlockers c n H col).card ≤ (resB c n H col - resB c n H col).card := by
      rw [← card_resB c n H col]
      calc (resB c n H col).card = ((resB c n H col).image fun x => x - b₀).card :=
            (card_image_of_injective _ (sub_left_injective)).symm
        _ ≤ (resB c n H col - resB c n H col).card := card_le_card hinj
    have htot : ((resB c n H col - resB c n H col) ∪ (resA c n col ∪ -(resA c n col))).card ≤ n := by
      simpa [ZMod.card] using card_le_univ ((resB c n H col - resB c n H col) ∪ (resA c n col ∪ -(resA c n col)))
    rw [card_union_of_disjoint hdis, hcardA] at htot
    omega
  · have hB0 : (futureBlockers c n H col).card = 0 := by
      rw [← card_resB c n H col]
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hB)
    have htot : (resA c n col ∪ -(resA c n col)).card ≤ n := by
      simpa [ZMod.card] using card_le_univ (resA c n col ∪ -(resA c n col))
    rw [hcardA] at htot
    omega

theorem three_mul_futureBlockers_le {k : ℕ} {c : ℕ → Fin k} {n H : ℕ} {col : Fin k}
    (hn : 0 < n) (hc : SchurColoring (n - 1) c) (hleg : IsLegalAt c n col) :
    3 * (futureBlockers c n H col).card ≤ n := by
  have h1 := two_mul_prefixClass_add_futureBlockers_le (H := H) hn hc hleg
  have h2 : (futureBlockers c n H col).card ≤ (prefixClass c n col).card :=
    card_le_card (futureBlockers_subset_prefixClass c n H col)
  omega

theorem futureBlockers_card_le_div_three {k : ℕ} {c : ℕ → Fin k} {n H : ℕ} {col : Fin k}
    (hn : 0 < n) (hc : SchurColoring (n - 1) c) (hleg : IsLegalAt c n col) :
    (futureBlockers c n H col).card ≤ n / 3 := by
  have h := three_mul_futureBlockers_le (H := H) hn hc hleg
  omega

/-! ### Part V: Cauchy–Davenport prime bound, Kneser `(n/4 → n/3)` stability, and `n = 1779` -/

/-- **Prime Cauchy–Davenport future-blocker bound**: when `p` is prime,
`2 * |A| + 2 * |B| ≤ p + 1` (hence `|B| ≤ (p + 1) / 4`, a 25% improvement over `p / 3`). -/
theorem two_mul_prefix_add_two_mul_futureBlockers_le_prime {k : ℕ} {c : ℕ → Fin k}
    {p H : ℕ} {col : Fin k}
    (hp : Nat.Prime p) (hc : SchurColoring (p - 1) c) (hleg : IsLegalAt c p col) :
    2 * (prefixClass c p col).card + 2 * (futureBlockers c p H col).card ≤ p + 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdis := disjoint_sub_resB_resA (H := H) (col := col) hc
  have hcardA := card_resA_union_neg hleg
  by_cases hB : (resB c p H col).Nonempty
  · obtain ⟨x, hx⟩ := hB
    have hneg : (-(resB c p H col)).Nonempty := ⟨-x, by simpa using hx⟩
    have hcd := ZMod.cauchy_davenport hp (s := resB c p H col) (t := -(resB c p H col)) ⟨x, hx⟩ hneg
    rw [card_neg, ← sub_eq_add_neg, card_resB c p H col] at hcd
    have htot : ((resB c p H col - resB c p H col) ∪ (resA c p col ∪ -(resA c p col))).card ≤ p := by
      simpa [ZMod.card] using card_le_univ ((resB c p H col - resB c p H col) ∪ (resA c p col ∪ -(resA c p col)))
    rw [card_union_of_disjoint hdis, hcardA] at htot
    have hA_pos : 0 < (prefixClass c p col).card := by
      rw [← card_resA c p col]
      exact card_pos.mpr ⟨x, resB_subset_resA c p H col hx⟩
    omega
  · have hB0 : (futureBlockers c p H col).card = 0 := by
      rw [← card_resB c p H col]
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hB)
    have htot : (resA c p col ∪ -(resA c p col)).card ≤ p := by
      simpa [ZMod.card] using card_le_univ (resA c p col ∪ -(resA c p col))
    rw [hcardA] at htot
    omega

theorem futureBlockers_card_le_quarter_prime {k : ℕ} {c : ℕ → Fin k}
    {p H : ℕ} {col : Fin k}
    (hp : Nat.Prime p) (hc : SchurColoring (p - 1) c) (hleg : IsLegalAt c p col) :
    (futureBlockers c p H col).card ≤ (p + 1) / 4 := by
  have h1 := two_mul_prefix_add_two_mul_futureBlockers_le_prime (H := H) hp hc hleg
  have h2 : (futureBlockers c p H col).card ≤ (prefixClass c p col).card :=
    card_le_card (futureBlockers_subset_prefixClass c p H col)
  omega

/-- Uniqueness of the index-`3` subgroup in `ZMod n`: when `n = 3 * h` (`0 < h`), any
`AddSubgroup (ZMod n)` whose `subFinset` has size `h` and quotient image size `3` consists
precisely of the elements whose `val` is divisible by `3`. -/
private theorem subFinset_eq_mod3_zero_of_index_three {n h : ℕ} [NeZero n]
    (hn : n = 3 * h) (hh : 0 < h) (K : AddSubgroup (ZMod n))
    [DecidableEq (ZMod n ⧸ K)]
    (hcard : (subFinset K).card = h)
    (hquot : ((univ : Finset (ZMod n)).image (QuotientAddGroup.mk' K)).card = 3) :
    ∀ z : ZMod n, z ∈ subFinset K ↔ z.val % 3 = 0 := by
  let π := QuotientAddGroup.mk' K
  -- Pigeonhole on `0, 1, 2, 3` mapped into the `3`-element quotient `(univ.image π)`:
  have hmaps : ∀ i ∈ range 4, π (i : ZMod n) ∈ (univ : Finset (ZMod n)).image π := by
    intro i _
    exact mem_image_of_mem π (mem_univ _)
  have hlt : ((univ : Finset (ZMod n)).image π).card < (range 4).card := by
    dsimp only [π]
    rw [hquot, card_range]
    decide
  obtain ⟨i, hi, j, hj, hij, hπeq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  rw [mem_range] at hi hj
  -- Extract `d = |j - i| ∈ {1, 2, 3}` with `(d : ZMod n) ∈ K`:
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 ∧ ((d : ℕ) : ZMod n) ∈ K := by
    rcases lt_trichotomy i j with hlt_ij | rfl | hgt_ij
    · refine ⟨j - i, by omega, by omega, ?_⟩
      have hcast : (((j - i : ℕ) : ZMod n)) = (j : ZMod n) - (i : ZMod n) :=
        Nat.cast_sub hlt_ij.le
      have hπ0 : π (((j - i : ℕ) : ZMod n)) = 0 := by
        rw [hcast, map_sub, hπeq, sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).mp hπ0
    · exact absurd rfl hij
    · refine ⟨i - j, by omega, by omega, ?_⟩
      have hcast : (((i - j : ℕ) : ZMod n)) = (i : ZMod n) - (j : ZMod n) :=
        Nat.cast_sub hgt_ij.le
      have hπ0 : π (((i - j : ℕ) : ZMod n)) = 0 := by
        rw [hcast, map_sub, hπeq, sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).mp hπ0
  obtain ⟨d, hd1, hd3, hdK⟩ := hex_d
  -- Helper: `(1 : ZMod n) ∈ K` contradicts `h < 3 * h`
  have not_one : ((1 : ℕ) : ZMod n) ∉ K := by
    intro h1K
    have hall : (univ : Finset (ZMod n)) ⊆ subFinset K := by
      intro z _
      rw [mem_subFinset]
      have hz_eq : z = z.val • ((1 : ℕ) : ZMod n) := by simp
      rw [hz_eq]
      exact K.nsmul_mem h1K z.val
    have hle := card_le_card hall
    rw [card_univ, ZMod.card, hcard] at hle
    omega
  -- Helper: `(2 : ZMod n) ∈ K` also contradicts `(subFinset K).card = h`
  have not_two : ((2 : ℕ) : ZMod n) ∉ K := by
    intro h2K
    by_cases heven : h % 2 = 0
    · obtain ⟨t, rfl⟩ : 2 ∣ h := Nat.dvd_of_mod_eq_zero heven
      have ht : 0 < t := by omega
      let E := (range (3 * t)).image fun u : ℕ => ((2 * u : ℕ) : ZMod n)
      have hE_sub : E ⊆ subFinset K := by
        intro z hz
        obtain ⟨u, _, rfl⟩ := mem_image.mp hz
        rw [mem_subFinset]
        have heq : ((2 * u : ℕ) : ZMod n) = u • ((2 : ℕ) : ZMod n) := by
          simp [mul_comm 2 u]
        rw [heq]
        exact K.nsmul_mem h2K u
      have hE_card : E.card = 3 * t := by
        rw [card_image_of_injOn]
        · simp
        · intro u₁ hu₁ u₂ hu₂ hEq
          rw [mem_coe, mem_range] at hu₁ hu₂
          have hv := congrArg ZMod.val hEq
          dsimp only at hv
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          omega
      have hle := card_le_card hE_sub
      rw [hE_card, hcard] at hle
      omega
    · -- `h` odd implies `n = 3 * h` odd, so `((n + 1) / 2) • 2 = n + 1 = 1 ∈ K`
      have hn_odd : n % 2 = 1 := by omega
      let q := (n + 1) / 2
      have hq2 : 2 * q = n + 1 := by omega
      have h1_mem : ((1 : ℕ) : ZMod n) ∈ K := by
        have heq : ((1 : ℕ) : ZMod n) = q • ((2 : ℕ) : ZMod n) := by
          have : q • ((2 : ℕ) : ZMod n) = ((2 * q : ℕ) : ZMod n) := by
            simp [mul_comm]
          rw [this, hq2, Nat.cast_add, ZMod.natCast_self, zero_add]
        rw [heq]
        exact K.nsmul_mem h2K q
      exact not_one h1_mem
  have hd_eq : d = 3 := by
    interval_cases d
    · exact absurd hdK not_one
    · exact absurd hdK not_two
    · rfl
  subst hd_eq
  -- Now `(3 : ZMod n) ∈ K`, so the `h` multiples of `3` fill `subFinset K`
  let M3 := (range h).image fun u : ℕ => ((3 * u : ℕ) : ZMod n)
  have hM3_sub : M3 ⊆ subFinset K := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := mem_image.mp hz
    rw [mem_subFinset]
    have heq : ((3 * u : ℕ) : ZMod n) = u • ((3 : ℕ) : ZMod n) := by
      simp [mul_comm 3 u]
    rw [heq]
    exact K.nsmul_mem hdK u
  have hM3_card : M3.card = h := by
    rw [card_image_of_injOn]
    · simp
    · intro u₁ hu₁ u₂ hu₂ hEq
      rw [mem_coe, mem_range] at hu₁ hu₂
      have hv := congrArg ZMod.val hEq
      dsimp only at hv
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
  have hK_eq : subFinset K = M3 :=
    (eq_of_subset_of_card_le hM3_sub (by rw [hcard, hM3_card])).symm
  intro z
  rw [hK_eq]
  constructor
  · intro hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    rw [mem_range] at hu
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro hmod
    refine mem_image.mpr ⟨z.val / 3, mem_range.mpr ?_, ?_⟩
    · have hlt_z : z.val < n := ZMod.val_lt z
      omega
    · have hmul : 3 * (z.val / 3) = z.val := by omega
      rw [hmul, ZMod.natCast_zmod_val]

/-- Pure `ℕ` arithmetic step for Kneser's index dichotomy (kept free of `Finset`/`ZMod` `let`-terms
so `omega` runs in linear time with zero `whnf` unfolding). -/
private theorem kneser_nat_dichotomy {n m h r a_cnt b_cnt : ℕ}
    (_hh_pos : 0 < h) (hr_pos : 1 ≤ r) (hb_pos : 1 ≤ b_cnt)
    (hb_le_a : b_cnt ≤ a_cnt) (hb_le_rh : b_cnt ≤ r * h)
    (hn_eq : n = m * h) (hkneser : 2 * (r * h) + 2 * a_cnt ≤ n + h) :
    (2 * a_cnt + 2 * b_cnt ≤ n + 1 ∧ 4 * b_cnt ≤ n + 1) ∨
    (m = 3 ∧ r = 1) ∨
    (4 ≤ m ∧ 2 * a_cnt + 2 * b_cnt ≤ n + n / m ∧
      (4 * b_cnt ≤ n ∨ (5 ≤ m ∧ m % 2 = 1 ∧ 4 * b_cnt ≤ n + n / m))) := by
  have h2a2b : 2 * a_cnt + 2 * b_cnt ≤ n + h := by omega
  have h4b : 4 * b_cnt ≤ n + h := by omega
  have h_rh_ge : h ≤ r * h := by simpa using Nat.mul_le_mul_right h hr_pos
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt
    have hm1 : m * h ≤ 1 * h := Nat.mul_le_mul_right h (by omega)
    omega
  by_cases hm2 : m = 2
  · have hn2 : n = 2 * h := by rw [hn_eq, hm2]
    have hr1 : r = 1 := by
      by_contra hr_ne
      have : 2 * h ≤ r * h := Nat.mul_le_mul_right h (by omega)
      omega
    have hrh_eq : r * h = h := by rw [hr1, one_mul]
    left
    exact ⟨by omega, by omega⟩
  · by_cases hm3 : m = 3
    · have hn3 : n = 3 * h := by rw [hn_eq, hm3]
      have hr1 : r = 1 := by
        by_contra hr_ne
        have : 2 * h ≤ r * h := Nat.mul_le_mul_right h (by omega)
        omega
      exact Or.inr (Or.inl ⟨hm3, hr1⟩)
    · have hm4 : 4 ≤ m := by omega
      have hnm : n / m = h := by
        rw [hn_eq, Nat.mul_div_cancel_left h (by omega)]
      by_cases hh1 : h = 1
      · left
        exact ⟨by omega, by omega⟩
      · right; right
        refine ⟨hm4, by rw [hnm]; exact h2a2b, ?_⟩
        by_cases h4b_le : 4 * b_cnt ≤ n
        · exact Or.inl h4b_le
        · right
          have hm_odd : m % 2 = 1 := by
            by_contra hm_even
            obtain ⟨t, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
            have hn2t : n = 2 * (t * h) := by rw [hn_eq, mul_assoc]
            by_cases hrt : 2 * r ≤ t
            · have h1 : (2 * r) * h ≤ t * h := Nat.mul_le_mul_right h hrt
              have h2 : 2 * (r * h) ≤ t * h := by simpa [mul_assoc] using h1
              omega
            · have h1 : (t + 1) * h ≤ (2 * r) * h := Nat.mul_le_mul_right h (by omega)
              have h2 : t * h + h ≤ 2 * (r * h) := by
                simpa [add_mul, one_mul, mul_assoc] using h1
              omega
          exact ⟨by omega, hm_odd, by rw [hnm]; exact h4b⟩

/-- **Kneser `(n/4 → n/3)` Future-Blocker Dichotomy**:
for any proper prefix on `[1, n - 1]` (`0 < n`), legal colour `col` at `n`, and nonempty
`B = futureBlockers c n H col` (`A = prefixClass c n col`), either:
1. *(Non-mod-3 Kneser regime)*: `4 * #B ≤ n` and `2 * #A + 2 * #B ≤ n + 1`, **or** there exists a
   divisor `m ∣ n` (`4 ≤ m`) with `2 * #A + 2 * #B ≤ n + n / m` (and when `4 * #B > n`, `m` is odd
   with `5 ≤ m` and `4 * #B ≤ n + n / m`);
2. *(Mod-3 periodic regime)*: `3 ∣ n`, `A` contains **no** multiples of `3`, and `B` lies inside a
   single nonzero residue class `r ∈ {1, 2}` modulo `3`. -/
theorem kneser_futureBlockers_dichotomy {k : ℕ} {c : ℕ → Fin k} {n H : ℕ} {col : Fin k}
    (hn : 0 < n) (hc : SchurColoring (n - 1) c) (hleg : IsLegalAt c n col)
    (hBne : (futureBlockers c n H col).Nonempty) :
    ((2 * (prefixClass c n col).card + 2 * (futureBlockers c n H col).card ≤ n + 1 ∧
        4 * (futureBlockers c n H col).card ≤ n + 1) ∨
      (∃ m : ℕ, 4 ≤ m ∧ m ∣ n ∧
        2 * (prefixClass c n col).card + 2 * (futureBlockers c n H col).card ≤ n + n / m ∧
        (4 * (futureBlockers c n H col).card ≤ n ∨ (5 ≤ m ∧ m % 2 = 1 ∧
          4 * (futureBlockers c n H col).card ≤ n + n / m)))) ∨
    (3 ∣ n ∧ (∀ a ∈ prefixClass c n col, a % 3 ≠ 0) ∧
      ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ ∀ b ∈ futureBlockers c n H col, b % 3 = r) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hB_ne : (resB c n H col).Nonempty := hBne.image _
  have hnegB_ne : (-(resB c n H col)).Nonempty := by
    obtain ⟨x, hx⟩ := hB_ne
    exact ⟨-x, by simpa using hx⟩
  have hKneser := kneser_addition hB_ne hnegB_ne
  generalize hK_def : finsetStab (resB c n H col + -(resB c n H col)) = K at hKneser
  rw [← sub_eq_add_neg] at hKneser
  have hneg_add : (-(resB c n H col) + subFinset K).card = (resB c n H col + subFinset K).card := by
    have hset : -(resB c n H col) + subFinset K = -(resB c n H col + subFinset K) := by
      ext z
      simp only [mem_add, mem_neg', mem_subFinset]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        refine ⟨-u, hu, -v, K.neg_mem hv, by abel⟩
      · intro hz
        obtain ⟨u, hu, v, hv, hEq⟩ := hz
        refine ⟨-u, by simpa using hu, -v, K.neg_mem hv, ?_⟩
        have : -u + -v = -(u + v) := by abel
        rw [this, hEq, neg_neg]
    rw [hset, card_neg]
  have hh_pos : 0 < (subFinset K).card := card_subFinset_pos K
  have hr_pos : 1 ≤ ((resB c n H col).image (QuotientAddGroup.mk' K)).card :=
    card_pos.mpr (hB_ne.image _)
  have hBK_eq : (resB c n H col + subFinset K).card =
      ((resB c n H col).image (QuotientAddGroup.mk' K)).card * (subFinset K).card :=
    card_add_subFinset_eq_mul_image (resB c n H col) K
  have huniv_eq : (univ : Finset (ZMod n)) + subFinset K = univ := by
    ext z
    simp only [mem_univ, iff_true]
    exact mem_add.mpr ⟨z, mem_univ z, 0, zero_mem_subFinset K, add_zero z⟩
  have hn_eq : n = ((univ : Finset (ZMod n)).image (QuotientAddGroup.mk' K)).card * (subFinset K).card := by
    have h1 := card_add_subFinset_eq_mul_image (univ : Finset (ZMod n)) K
    rw [huniv_eq, card_univ, ZMod.card] at h1
    exact h1
  have hm_dvd : ((univ : Finset (ZMod n)).image (QuotientAddGroup.mk' K)).card ∣ n :=
    ⟨(subFinset K).card, hn_eq⟩
  have hdis := disjoint_sub_resB_resA (H := H) (col := col) hc
  have hcardA := card_resA_union_neg hleg
  have htot : (resB c n H col - resB c n H col).card + 2 * (prefixClass c n col).card ≤ n := by
    have h1 : ((resB c n H col - resB c n H col) ∪ (resA c n col ∪ -(resA c n col))).card ≤ n := by
      simpa [ZMod.card] using
        card_le_univ ((resB c n H col - resB c n H col) ∪ (resA c n col ∪ -(resA c n col)))
    rwa [card_union_of_disjoint hdis, hcardA] at h1
  have hb_le_a : (futureBlockers c n H col).card ≤ (prefixClass c n col).card :=
    card_le_card (futureBlockers_subset_prefixClass c n H col)
  have hb_pos : 1 ≤ (futureBlockers c n H col).card := card_pos.mpr hBne
  have hb_le_rh : (futureBlockers c n H col).card ≤
      ((resB c n H col).image (QuotientAddGroup.mk' K)).card * (subFinset K).card := by
    rw [← card_resB c n H col, ← hBK_eq]
    exact card_le_card (subset_add_subFinset (resB c n H col) K)
  have hkneser_main :
      2 * (((resB c n H col).image (QuotientAddGroup.mk' K)).card * (subFinset K).card) +
        2 * (prefixClass c n col).card ≤ n + (subFinset K).card := by
    rw [hneg_add, hBK_eq] at hKneser
    omega
  rcases kneser_nat_dichotomy hh_pos hr_pos hb_pos hb_le_a hb_le_rh hn_eq hkneser_main with
      hcase1 | ⟨hm3, hr1⟩ | ⟨hm4, h2a2b, h4b_branch⟩
  · exact Or.inl (Or.inl hcase1)
  · right
    have hn3 : n = 3 * (subFinset K).card := hn_eq.trans (by rw [hm3])
    have hK_mod3 := subFinset_eq_mod3_zero_of_index_three hn3 hh_pos K rfl hm3
    have hK_sub_BB : subFinset K ⊆ resB c n H col - resB c n H col := by
      intro z hz
      obtain ⟨b₀, hb₀⟩ := hB_ne
      have h0_mem : (0 : ZMod n) ∈ resB c n H col - resB c n H col :=
        mem_sub.mpr ⟨b₀, hb₀, b₀, hb₀, sub_self b₀⟩
      have hzK : z ∈ finsetStab (resB c n H col - resB c n H col) := by
        rw [sub_eq_add_neg, hK_def]
        exact mem_subFinset.mp hz
      have hstab : z +ᵥ (resB c n H col - resB c n H col) = resB c n H col - resB c n H col :=
        mem_finsetStab.mp hzK
      have h1 : z + 0 ∈ z +ᵥ (resB c n H col - resB c n H col) :=
        Finset.vadd_mem_vadd_finset h0_mem
      rwa [hstab, add_zero] at h1
    refine ⟨⟨(subFinset K).card, hn3⟩, ?_, ?_⟩
    · intro a ha ha3
      have ha_lt : a < n := by
        obtain ⟨_, ha2, _⟩ := mem_prefixClass.mp ha
        omega
      have ha_in_K : (a : ZMod n) ∈ subFinset K := by
        rw [hK_mod3, ZMod.val_natCast_of_lt ha_lt]
        exact ha3
      exact disjoint_left.mp hdis (hK_sub_BB ha_in_K) (mem_union_left _ (mem_image_of_mem _ ha))
    · obtain ⟨x₀, hx₀⟩ := hBne
      have hx₀A : x₀ ∈ prefixClass c n col := futureBlockers_subset_prefixClass c n H col hx₀
      have hx₀_lt : x₀ < n := by
        obtain ⟨_, hx2, _⟩ := mem_prefixClass.mp hx₀A
        omega
      have hx₀_mod_ne0 : x₀ % 3 ≠ 0 := by
        intro h0
        have h_in_K : (x₀ : ZMod n) ∈ subFinset K := by
          rw [hK_mod3, ZMod.val_natCast_of_lt hx₀_lt]
          exact h0
        exact disjoint_left.mp hdis (hK_sub_BB h_in_K) (mem_union_left _ (mem_image_of_mem _ hx₀A))
      refine ⟨x₀ % 3, by omega, ?_⟩
      intro b hb
      have hbA : b ∈ prefixClass c n col := futureBlockers_subset_prefixClass c n H col hb
      have hb_lt : b < n := by
        obtain ⟨_, hb2, _⟩ := mem_prefixClass.mp hbA
        omega
      have hπ_same :
          QuotientAddGroup.mk' K (b : ZMod n) = QuotientAddGroup.mk' K (x₀ : ZMod n) := by
        have hb_im : QuotientAddGroup.mk' K (b : ZMod n) ∈
            (resB c n H col).image (QuotientAddGroup.mk' K) :=
          mem_image_of_mem _ (mem_image_of_mem _ hb)
        have hx_im : QuotientAddGroup.mk' K (x₀ : ZMod n) ∈
            (resB c n H col).image (QuotientAddGroup.mk' K) :=
          mem_image_of_mem _ (mem_image_of_mem _ hx₀)
        obtain ⟨q, hq⟩ := card_eq_one.mp hr1
        rw [hq] at hb_im hx_im
        rw [mem_singleton.mp hb_im, mem_singleton.mp hx_im]
      rcases le_total x₀ b with hle | hle
      · have hcast : (((b - x₀ : ℕ) : ZMod n)) = (b : ZMod n) - (x₀ : ZMod n) :=
          Nat.cast_sub hle
        have hπ0 : QuotientAddGroup.mk' K (((b - x₀ : ℕ) : ZMod n)) = 0 := by
          rw [hcast, map_sub, hπ_same, sub_self]
        have hmemK : (((b - x₀ : ℕ) : ZMod n)) ∈ subFinset K :=
          mem_subFinset.mpr ((QuotientAddGroup.eq_zero_iff _).mp hπ0)
        rw [hK_mod3, ZMod.val_natCast_of_lt (by omega)] at hmemK
        omega
      · have hcast : (((x₀ - b : ℕ) : ZMod n)) = (x₀ : ZMod n) - (b : ZMod n) :=
          Nat.cast_sub hle
        have hπ0 : QuotientAddGroup.mk' K (((x₀ - b : ℕ) : ZMod n)) = 0 := by
          rw [hcast, map_sub, hπ_same, sub_self]
        have hmemK : (((x₀ - b : ℕ) : ZMod n)) ∈ subFinset K :=
          mem_subFinset.mpr ((QuotientAddGroup.eq_zero_iff _).mp hπ0)
        rw [hK_mod3, ZMod.val_natCast_of_lt (by omega)] at hmemK
        omega
  · exact Or.inl (Or.inr ⟨_, hm4, hm_dvd, h2a2b, h4b_branch⟩)

/-- **Exact `#B = n / 3` Mod-3 Equality Characterization**:
`3 * #B = n` (`0 < n`) forces `3 ∣ n`, `B = A`, and `A` equal to one complete nonzero residue
class modulo `3` in `[1, n - 1]` (with every element `≤ H`). -/
theorem eq_mod3_coset_of_three_mul_card_eq {k : ℕ} {c : ℕ → Fin k} {n H : ℕ} {col : Fin k}
    (hn : 0 < n) (hc : SchurColoring (n - 1) c) (hleg : IsLegalAt c n col)
    (heq : 3 * (futureBlockers c n H col).card = n) :
    3 ∣ n ∧ futureBlockers c n H col = prefixClass c n col ∧
      ∃ r : ℕ, (r = 1 ∨ r = 2) ∧
        prefixClass c n col = (Icc 1 (n - 1)).filter (fun x => x % 3 = r) ∧
        ∀ x ∈ prefixClass c n col, x ≤ H := by
  have hb_pos : 0 < (futureBlockers c n H col).card := by omega
  have hBne : (futureBlockers c n H col).Nonempty := card_pos.mp hb_pos
  have h2a := two_mul_prefixClass_add_futureBlockers_le (H := H) hn hc hleg
  have hsub := futureBlockers_subset_prefixClass c n H col
  have hBA : futureBlockers c n H col = prefixClass c n col :=
    eq_of_subset_of_card_le hsub (by omega)
  rcases kneser_futureBlockers_dichotomy hn hc hleg hBne with (⟨h1, h2⟩ | ⟨m, hm4, _, h2a2b, _⟩) | ⟨h3dvd, _, r, hr, hrmod⟩
  · -- `4 * #B ≤ n + 1` with `n = 3 * #B` forces `#B ≤ 1`, i.e. `n = 3`, which IS divisible by 3!
    have hb1 : (futureBlockers c n H col).card = 1 := by omega
    have hn3 : n = 3 := by omega
    subst hn3
    obtain ⟨x, hx⟩ := card_eq_one.mp hb1
    have hxA : x ∈ prefixClass c 3 col := by rw [← hBA, hx]; simp
    obtain ⟨hx1, hx2, _⟩ := mem_prefixClass.mp hxA
    have hxH : x ≤ H := (mem_futureBlockers.mp (by rw [hx]; simp)).2.1
    refine ⟨⟨1, rfl⟩, hBA, x, by omega, ?_, ?_⟩
    · rw [← hBA, hx]
      ext y
      simp only [mem_singleton, mem_filter, mem_Icc]
      omega
    · intro y hy
      rw [← hBA, hx, mem_singleton] at hy
      omega
  · -- `2 * #A + 2 * #B ≤ n + n / m` with `m ≥ 4` and `n = 3 * #B`, `#A = #B`:
    -- `4 * #B ≤ 3 * #B + (3 * #B) / m`, impossible since `m ≥ 4` and `#B ≥ 1`!
    have hdiv_lt : n / m < (futureBlockers c n H col).card := by
      by_contra hge
      have hmul : 4 * (futureBlockers c n H col).card ≤ m * (n / m) :=
        Nat.mul_le_mul hm4 (by omega)
      have hmd : m * (n / m) ≤ n := Nat.mul_div_le n m
      omega
    omega
  · refine ⟨h3dvd, hBA, r, hr, ?_, ?_⟩
    · let C_r := (Icc 1 (n - 1)).filter fun x => x % 3 = r
      have hA_sub : prefixClass c n col ⊆ C_r := by
        intro x hx
        obtain ⟨hx1, hx2, _⟩ := mem_prefixClass.mp hx
        rw [← hBA] at hx
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hx1, hx2⟩, hrmod x hx⟩
      -- Count `C_r`: for `n = 3 * q`, `{x ∈ [1, 3q - 1] : x % 3 = r}` (`r ∈ {1, 2}`) has size `q`
      obtain ⟨q, hq⟩ := h3dvd
      have hq_eq : q = (futureBlockers c n H col).card := by omega
      let img := (range q).image fun u : ℕ => 3 * u + r
      have himg_eq : C_r = img := by
        ext x
        simp only [C_r, img, mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hxr⟩
          refine ⟨x / 3, by omega, by omega⟩
        · rintro ⟨u, hu, rfl⟩
          refine ⟨⟨by omega, by omega⟩, by omega⟩
      have hCr_card : C_r.card = q := by
        rw [himg_eq, card_image_of_injective]
        · simp
        · intro u₁ u₂ hEq
          dsimp only at hEq
          omega
      exact eq_of_subset_of_card_le hA_sub (by rw [hCr_card, hq_eq, hBA])
    · intro x hx
      rw [← hBA] at hx
      exact (mem_futureBlockers.mp hx).2.1

/-- **`n = 1779` Kneser Stability Specialization**:
for any proper colouring of `[1, 1778]` and legal colour `col` at `1779`, either
`#B ≤ 445` (with `2 * #A + 2 * #B ≤ 1782`), or `A` avoids all multiples of `3` and `B` lies in a
single nonzero residue class modulo `3` (so `#B ≥ 446` already forces mod-`3` structure, 148
sites below `1779 / 3 = 593`). -/
theorem futureBlockers_1779_dichotomy {k : ℕ} {c : ℕ → Fin k} {H : ℕ} {col : Fin k}
    (hc : SchurColoring 1778 c) (hleg : IsLegalAt c 1779 col) :
    ((futureBlockers c 1779 H col).card ≤ 445 ∧
      2 * (prefixClass c 1779 col).card + 2 * (futureBlockers c 1779 H col).card ≤ 1782) ∨
    ((∀ a ∈ prefixClass c 1779 col, a % 3 ≠ 0) ∧
      ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ ∀ b ∈ futureBlockers c 1779 H col, b % 3 = r) := by
  by_cases hBne : (futureBlockers c 1779 H col).Nonempty
  · rcases kneser_futureBlockers_dichotomy (by decide : 0 < 1779) hc hleg hBne with
      (⟨h1, h2⟩ | ⟨m, hm4, hmdvd, h2a2b, _⟩) | ⟨_, hno3, hcoset⟩
    · left
      exact ⟨by omega, by omega⟩
    · left
      -- Since `1779 = 3 * 593` and `593` is prime, any divisor `m ≥ 4` of `1779` satisfies `m ≥ 593`,
      -- so `1779 / m ≤ 3`!
      have hm_ge : 593 ≤ m := by
        rcases hmdvd with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq
          · exact hpos
        have hq_le : q ≤ 444 := by
          by_contra hgt
          have hmul : 4 * 445 ≤ m * q := Nat.mul_le_mul hm4 (by omega)
          omega
        have h593_prime : Nat.Prime 593 := by norm_num
        have h593_dvd_mq : 593 ∣ m * q := ⟨3, by omega⟩
        rcases h593_prime.dvd_mul.mp h593_dvd_mq with h593m | h593q
        · exact Nat.le_of_dvd (by omega) h593m
        · have := Nat.le_of_dvd hq_pos h593q
          omega
      have hdiv_le : 1779 / m ≤ 3 := by
        by_contra hgt
        have hmul : 593 * 4 ≤ m * (1779 / m) := Nat.mul_le_mul hm_ge (by omega)
        have hmd : m * (1779 / m) ≤ 1779 := Nat.mul_div_le 1779 m
        omega
      have hb_le_a : (futureBlockers c 1779 H col).card ≤ (prefixClass c 1779 col).card :=
        card_le_card (futureBlockers_subset_prefixClass c 1779 H col)
      exact ⟨by omega, by omega⟩
    · right
      exact ⟨hno3, hcoset⟩
  · left
    have hB0 : (futureBlockers c 1779 H col).card = 0 :=
      card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hBne)
    have h2a := two_mul_prefixClass_add_futureBlockers_le (H := H) (by decide : 0 < 1779) hc hleg
    exact ⟨by omega, by omega⟩

/-! ### Part VI: Next-site blocker floor and unblocking across upper-half safe switches -/

instance instDecidableIsLegalAt {k : ℕ} (c : ℕ → Fin k) (n : ℕ) (col : Fin k) :
    Decidable (IsLegalAt c n col) := by
  unfold IsLegalAt
  infer_instance

/-- Allowed colours at position `n` under simultaneous upper-half safe switches on `[1, L]`:
positions outside `(L / 2, L]` keep `{w n}`, while upper-half positions `n ∈ (L / 2, L]` allow
`w n` together with every colour legal at `n` having `futureBlockers w n (L - n) col = ∅`. -/
def upperSafePalette {k : ℕ} (w : ℕ → Fin k) (L n : ℕ) : Finset (Fin k) :=
  if L / 2 < n ∧ n ≤ L then
    insert (w n) (univ.filter fun col =>
      IsLegalAt w n col ∧ futureBlockers w n (L - n) col = ∅)
  else
    {w n}

theorem self_mem_upperSafePalette {k : ℕ} (w : ℕ → Fin k) (L n : ℕ) :
    w n ∈ upperSafePalette w L n := by
  unfold upperSafePalette
  split_ifs <;> simp

theorem upperSafePalette_nonempty {k : ℕ} (w : ℕ → Fin k) (L n : ℕ) :
    (upperSafePalette w L n).Nonempty :=
  ⟨w n, self_mem_upperSafePalette w L n⟩

theorem upperSafePalette_of_le_half {k : ℕ} (w : ℕ → Fin k) (L : ℕ) {n : ℕ}
    (hn : n ≤ L / 2) :
    upperSafePalette w L n = {w n} := by
  unfold upperSafePalette
  rw [ite_eq_right (by omega)]

theorem mem_upperSafePalette_upper {k : ℕ} (w : ℕ → Fin k) (L : ℕ) {n : ℕ}
    (hn₁ : L / 2 < n) (hn₂ : n ≤ L) {col : Fin k} :
    col ∈ upperSafePalette w L n ↔
      col = w n ∨ (IsLegalAt w n col ∧ futureBlockers w n (L - n) col = ∅) := by
  unfold upperSafePalette
  rw [ite_eq_left ⟨hn₁, hn₂⟩]
  simp

/-- `w'` belongs to the simultaneous upper-half safe-switch product of `w` on `[1, L]`. -/
def IsUpperSafeSwitch {k : ℕ} (L : ℕ) (w w' : ℕ → Fin k) : Prop :=
  ∀ n ∈ Icc 1 L, w' n ∈ upperSafePalette w L n

theorem isUpperSafeSwitch_refl {k : ℕ} (L : ℕ) (w : ℕ → Fin k) :
    IsUpperSafeSwitch L w w :=
  fun n _ => self_mem_upperSafePalette w L n

/-- Every member of the simultaneous upper-half safe-switch product of a proper word `w` on
`[1, L]` is proper on `[1, L]`. -/
theorem IsUpperSafeSwitch.schurColoring {k : ℕ} {w w' : ℕ → Fin k} {L : ℕ}
    (hw : SchurColoring L w) (hsw : IsUpperSafeSwitch L w w') :
    SchurColoring L w' := by
  apply schurColoring_of_upper_safe_switches hw
  · intro x hx1 hx2
    have hxL : x ∈ Icc 1 L := mem_Icc.mpr ⟨hx1, by omega⟩
    have hm := hsw x hxL
    rwa [upperSafePalette_of_le_half w L hx2, mem_singleton] at hm
  · intro n hn1 hn2
    have hnL : n ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, hn2⟩
    exact (mem_upperSafePalette_upper w L hn1 hn2).mp (hsw n hnL)

/-- Smaller summands `a ∈ [1, (L + 1) / 2]` whose complementary pair `(a, L + 1 - a)` summing to
`L + 1` is locked to `(col, col)` across the entire upper-half safe-switch product of `w`. -/
def lockedNextBlockers {k : ℕ} (w : ℕ → Fin k) (L : ℕ) (col : Fin k) : Finset ℕ :=
  (Icc 1 ((L + 1) / 2)).filter fun a =>
    upperSafePalette w L a = {col} ∧ upperSafePalette w L (L + 1 - a) = {col}

theorem mem_lockedNextBlockers_of_le_half {k : ℕ} {w : ℕ → Fin k} {L a : ℕ}
    {col : Fin k} (ha : a ≤ L / 2) :
    a ∈ lockedNextBlockers w L col ↔
      1 ≤ a ∧ w a = col ∧ upperSafePalette w L (L + 1 - a) = {col} := by
  simp only [lockedNextBlockers, mem_filter, mem_Icc, upperSafePalette_of_le_half w L ha,
    singleton_inj]
  constructor
  · rintro ⟨⟨ha1, -⟩, hwa, hup⟩
    exact ⟨ha1, hwa, hup⟩
  · rintro ⟨ha1, hwa, hup⟩
    exact ⟨⟨ha1, by omega⟩, hwa, hup⟩

theorem mem_lockedNextBlockers_midpoint_odd {k : ℕ} {w : ℕ → Fin k} {L : ℕ}
    {col : Fin k} (hodd : L % 2 = 1) :
    (L + 1) / 2 ∈ lockedNextBlockers w L col ↔
      upperSafePalette w L ((L + 1) / 2) = {col} := by
  have hmid : L + 1 - (L + 1) / 2 = (L + 1) / 2 := by omega
  have hge1 : 1 ≤ (L + 1) / 2 := by omega
  simp [lockedNextBlockers, hmid, hge1]

/-- **Safe-switch next-site blocker floor**: for every colouring `w'` in the simultaneous
upper-half safe-switch product of `w` on `[1, L]`, at least `(lockedNextBlockers w L col).card`
monochromatic pairs in colour `col` sum to `L + 1`. -/
theorem card_lockedNextBlockers_le_blockerCount {k : ℕ} {w w' : ℕ → Fin k} {L : ℕ}
    (hsw : IsUpperSafeSwitch L w w') (col : Fin k) :
    (lockedNextBlockers w L col).card ≤ blockerCount w' (L + 1) col := by
  unfold blockerCount lockedNextBlockers
  apply card_le_card
  intro a ha
  obtain ⟨haI, hpa, hpb⟩ := mem_filter.mp ha
  obtain ⟨ha1, ha2⟩ := mem_Icc.mp haI
  have haL : a ∈ Icc 1 L := mem_Icc.mpr ⟨ha1, by omega⟩
  have hbL : L + 1 - a ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, by omega⟩
  have hwa : w' a = col := by
    have hm := hsw a haL
    rwa [hpa, mem_singleton] at hm
  have hwb : w' (L + 1 - a) = col := by
    have hm := hsw (L + 1 - a) hbL
    rwa [hpb, mem_singleton] at hm
  exact mem_filter.mpr ⟨haI, hwa, hwb⟩

/-- **Attainment of the safe-switch next-site blocker floor**: for any proper word `w` on `[1, L]`
and any target colour `col`, there exists a proper word `w'` in the simultaneous upper-half
safe-switch product of `w` achieving `blockerCount w' (L + 1) col = (lockedNextBlockers w L col).card`. -/
theorem exists_upperSafeSwitch_blockerCount_eq {k : ℕ} {w : ℕ → Fin k} {L : ℕ}
    (hw : SchurColoring L w) (col : Fin k) :
    ∃ w' : ℕ → Fin k, IsUpperSafeSwitch L w w' ∧ SchurColoring L w' ∧
      blockerCount w' (L + 1) col = (lockedNextBlockers w L col).card := by
  have hpick : ∀ n : ℕ, ∃ d : Fin k,
      d ∈ upperSafePalette w L n ∧ (d = col ↔ upperSafePalette w L n = {col}) := by
    intro n
    by_cases h : ∃ d ∈ upperSafePalette w L n, d ≠ col
    · obtain ⟨d, hd, hne⟩ := h
      refine ⟨d, hd, ⟨fun hEq => (hne hEq).elim, fun hsing => ?_⟩⟩
      rw [hsing, mem_singleton] at hd
      exact (hne hd).elim
    · have hall : ∀ d ∈ upperSafePalette w L n, d = col :=
        fun d hd => by_contra fun hne => h ⟨d, hd, hne⟩
      have hmem : col ∈ upperSafePalette w L n := by
        have hw_mem := self_mem_upperSafePalette w L n
        rwa [hall (w n) hw_mem] at hw_mem
      have hsing : upperSafePalette w L n = {col} := by
        ext x
        simp only [mem_singleton]
        exact ⟨fun hx => hall x hx, fun hEq => hEq ▸ hmem⟩
      exact ⟨col, hmem, ⟨fun _ => hsing, fun _ => rfl⟩⟩
  choose w' hw' using hpick
  have hsw : IsUpperSafeSwitch L w w' := fun n _ => (hw' n).1
  refine ⟨w', hsw, hsw.schurColoring hw, ?_⟩
  unfold blockerCount lockedNextBlockers
  congr 1
  ext a
  simp only [mem_filter, (hw' a).2, (hw' (L + 1 - a)).2]

/-- **Per-colour safe-switch unblocking criterion**: a proper word `w` on `[1, L]` admits a
simultaneous upper-half safe-switch variant `w'` that extends properly to `L + 1` with colour
`col` at `L + 1` if and only if `lockedNextBlockers w L col = ∅`. -/
theorem exists_upperSafeSwitch_extension_iff_lockedNextBlockers_empty {k : ℕ}
    {w : ℕ → Fin k} {L : ℕ} (hw : SchurColoring L w) (col : Fin k) :
    (∃ w' : ℕ → Fin k, IsUpperSafeSwitch L w w' ∧
      SchurColoring (L + 1) (Function.update w' (L + 1) col)) ↔
      lockedNextBlockers w L col = ∅ := by
  constructor
  · rintro ⟨w', hsw, hext⟩
    have hw'_proper : SchurColoring ((L + 1) - 1) w' := by
      simpa using hsw.schurColoring hw
    have h0 : blockerCount w' (L + 1) col = 0 :=
      (schurColoring_update_iff hw'_proper col).mp hext
    have hle := card_lockedNextBlockers_le_blockerCount hsw col
    rw [h0, Nat.le_zero, card_eq_zero] at hle
    exact hle
  · intro hempty
    obtain ⟨w', hsw, hw'_proper, hcard⟩ := exists_upperSafeSwitch_blockerCount_eq hw col
    rw [hempty, card_empty] at hcard
    have hw'_sub : SchurColoring ((L + 1) - 1) w' := by simpa using hw'_proper
    exact ⟨w', hsw, (schurColoring_update_iff hw'_sub col).mpr hcard⟩

/-- **Safe-switch one-step extension criterion**: some simultaneous upper-half safe-switch word
`w'` of `w` extends properly to `[1, L + 1]` iff `∃ col, lockedNextBlockers w L col = ∅`. -/
theorem exists_upperSafeSwitch_extension_iff {k : ℕ} {w : ℕ → Fin k} {L : ℕ}
    (hw : SchurColoring L w) :
    (∃ w' : ℕ → Fin k, ∃ col : Fin k, IsUpperSafeSwitch L w w' ∧
      SchurColoring (L + 1) (Function.update w' (L + 1) col)) ↔
      ∃ col : Fin k, lockedNextBlockers w L col = ∅ := by
  constructor
  · rintro ⟨w', col, hsw, hext⟩
    exact ⟨col, (exists_upperSafeSwitch_extension_iff_lockedNextBlockers_empty hw col).mp
      ⟨w', hsw, hext⟩⟩
  · rintro ⟨col, hempty⟩
    obtain ⟨w', hsw, hext⟩ :=
      (exists_upperSafeSwitch_extension_iff_lockedNextBlockers_empty hw col).mpr hempty
    exact ⟨w', col, hsw, hext⟩

end ClassicalSchur.FutureBlockers
