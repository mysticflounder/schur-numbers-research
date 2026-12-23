/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Midpoint

/-!
# Monochromatic insertion blockers

The common arithmetic interface for the telemetry three-pin and four-pin
classifications.  All sums include repeated summands.  `TelemetryBan` also
includes the reverse-double rule: a pin at `t+t` forbids its colour at `t`.
The definitions are shared by real-valued classification and natural-valued
colouring applications.
-/

namespace ClassicalSchur

/-- A same-colour sum or positive-difference witness.  Positivity belongs
to the hypotheses of the particular colouring or classification theorem. -/
def TelemetryDirectBan {α : Type*} [Add α] (B : Finset α) (t : α) : Prop :=
  (∃ x ∈ B, ∃ y ∈ B, x + y = t) ∨
    (∃ x ∈ B, ∃ y ∈ B, x + t = y)

/-- All ordinary insertion blockers, including a repeated new summand. -/
def TelemetryBan {α : Type*} [Add α] (B : Finset α) (t : α) : Prop :=
  TelemetryDirectBan B t ∨ t + t ∈ B

/-- A finite pin class contains no ordinary Schur equation. -/
def TelemetrySumFree {α : Type*} [Add α] (B : Finset α) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x + y ∉ B

/-- One pin class forbids its colour at each of five consecutive multiples. -/
def TelemetryBlocksFive {α : Type*} [AddMonoid α] (B : Finset α) (d : α) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 5 → TelemetryBan B (j • d)

/-- The narrower version, without reverse-double witnesses. -/
def TelemetryDirectBlocksFive {α : Type*} [AddMonoid α]
    (B : Finset α) (d : α) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 5 → TelemetryDirectBan B (j • d)

theorem telemetryBlocksFive_nat_iff (B : Finset ℕ) (d : ℕ) :
    TelemetryBlocksFive B d ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ 5 → TelemetryBan B (j * d) := by
  simp only [TelemetryBlocksFive, nsmul_eq_mul, Nat.cast_id]

theorem telemetrySumFree_nat_iff (B : Finset ℕ) :
    TelemetrySumFree B ↔ SumFree (B : Set ℕ) := Iff.rfl

/-- No point already in a proper pin class is banned by that class. -/
theorem telemetryBan_not_mem {α : Type*} [Add α] {B : Finset α} {t : α}
    (hB : TelemetrySumFree B) (hban : TelemetryBan B t) : t ∉ B := by
  intro ht
  rcases hban with (⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩) | hdouble
  · apply hB x hx y hy
    rw [hxy]
    exact ht
  · apply hB x hx t ht
    rw [hxy]
    exact hy
  · exact hB t ht t ht hdouble

theorem telemetryBan_mono {α : Type*} [Add α] {B C : Finset α} {t : α}
    (hBC : B ⊆ C) (hban : TelemetryBan B t) : TelemetryBan C t := by
  rcases hban with (⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩) | hdouble
  · exact Or.inl (Or.inl ⟨x, hBC hx, y, hBC hy, hxy⟩)
  · exact Or.inl (Or.inr ⟨x, hBC hx, y, hBC hy, hxy⟩)
  · exact Or.inr (hBC hdouble)

/-- A monochromatic pin class forbids its colour at every ordinary ban. -/
theorem SchurColoring.ne_of_telemetryBan {k N t : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring N c) {B : Finset ℕ} {i : Fin k}
    (hB : ∀ x ∈ B, 0 < x ∧ x ≤ N)
    (hp : ∀ x ∈ B, c x = i) (ht : 0 < t) (htN : t ≤ N)
    (hb : TelemetryBan B t) : c t ≠ i := by
  intro hti
  rcases hb with (⟨x,hx,y,hy,hxy⟩ | ⟨x,hx,y,hy,hxy⟩) | hd
  · have hxc := hp x hx
    have hyc := hp y hy
    have he := hc x y (hB x hx).1 (hB y hy).1 (by omega)
      (hxc.trans hyc.symm)
    apply he
    rw [hxy, hti, hxc]
  · have hxc := hp x hx
    have hyc := hp y hy
    have he := hc x t (hB x hx).1 ht (by have := (hB y hy).2; omega)
      (hxc.trans hti.symm)
    apply he
    rw [hxy, hyc, hxc]
  · have he := hc t t ht ht (hB (t+t) hd).2 rfl
    exact he ((hp (t+t) hd).trans hti.symm)

/-- The five consecutive multiples cannot all use just two chosen colours. -/
theorem SchurColoring.not_two_colours_on_five_multiples {k N d : ℕ}
    {c : ℕ → Fin k} (hc : SchurColoring N c) (hd : 0 < d) (hN : 5*d ≤ N)
    (A B : Fin k)
    (hp : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → c (j*d) = A ∨ c (j*d) = B) : False := by
  have h1 := hp 1 (by omega) (by omega)
  have h2 := hp 2 (by omega) (by omega)
  have h3 := hp 3 (by omega) (by omega)
  have h4 := hp 4 (by omega) (by omega)
  have h5 := hp 5 (by omega) (by omega)
  simp only [one_mul] at h1
  have e12 : c (2*d) ≠ c d := by
    simpa only [two_mul] using hc d d hd hd (by omega) rfl
  have e24 : c (4*d) ≠ c (2*d) := by
    have he := hc (2*d) (2*d) (by omega) (by omega) (by omega) rfl
    simpa only [show 2*d + 2*d = 4*d by omega] using he
  have e13 : c d = c (3*d) → c (4*d) ≠ c d := by
    intro h
    have he := hc d (3*d) hd (by omega) (by omega) h
    simpa only [show d + 3*d = 4*d by omega] using he
  have e14 : c d = c (4*d) → c (5*d) ≠ c d := by
    intro h
    have he := hc d (4*d) hd (by omega) (by omega) h
    simpa only [show d + 4*d = 5*d by omega] using he
  have e23 : c (2*d) = c (3*d) → c (5*d) ≠ c (2*d) := by
    intro h
    have he := hc (2*d) (3*d) (by omega) (by omega) (by omega) h
    simpa only [show 2*d + 3*d = 5*d by omega] using he
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
    rcases h5 with h5 | h5 <;> simp_all

/-- A family of monochromatic ordinary blockers covering all but two
colours gives a contradiction.  Each support and target is in `[1,N]`. -/
theorem SchurColoring.not_telemetry_blocker_palette {ι : Type*} {k N d : ℕ}
    {c : ℕ → Fin k} (hc : SchurColoring N c) (hd : 0 < d) (hN : 5*d ≤ N)
    (blocks : ι → Finset ℕ) (colours : ι → Fin k) (A B : Fin k)
    (hcover : ∀ i : Fin k, i = A ∨ i = B ∨ ∃ j, colours j = i)
    (hsupport : ∀ j x, x ∈ blocks j → 0 < x ∧ x ≤ N)
    (hpins : ∀ j x, x ∈ blocks j → c x = colours j)
    (hblocks : ∀ j, TelemetryBlocksFive (blocks j) d) : False := by
  apply hc.not_two_colours_on_five_multiples hd hN A B
  intro n hn1 hn5
  rcases hcover (c (n*d)) with h | h | ⟨j,hj⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hb := (telemetryBlocksFive_nat_iff (blocks j) d).mp (hblocks j) n hn1 hn5
    have he := hc.ne_of_telemetryBan (hsupport j) (hpins j)
      (Nat.mul_pos hn1 hd) ((Nat.mul_le_mul_right d hn5).trans hN) hb
    exact False.elim (he hj.symm)

/-- The explicit `r`-blocker, `r+2`-colour obstruction, including `r=0`. -/
theorem SchurColoring.not_telemetry_r_blockers {r N d : ℕ}
    {c : ℕ → Fin (r+2)} (hc : SchurColoring N c) (hd : 0 < d) (hN : 5*d ≤ N)
    (blocks : Fin r → Finset ℕ)
    (hsupport : ∀ j x, x ∈ blocks j → 0 < x ∧ x ≤ N)
    (hpins : ∀ j x, x ∈ blocks j → c x = j.castAdd 2)
    (hblocks : ∀ j, TelemetryBlocksFive (blocks j) d) : False := by
  apply hc.not_telemetry_blocker_palette hd hN blocks (fun j => j.castAdd 2)
    (⟨r,by omega⟩ : Fin (r+2)) (⟨r+1,by omega⟩ : Fin (r+2)) _
    hsupport hpins hblocks
  intro i
  by_cases hi : i.val < r
  · exact Or.inr (Or.inr ⟨⟨i.val,hi⟩,by apply Fin.ext; rfl⟩)
  · have hval : i.val = r ∨ i.val = r+1 := by have := i.isLt; omega
    rcases hval with hval | hval
    · exact Or.inl (Fin.ext hval)
    · exact Or.inr (Or.inl (Fin.ext hval))

end ClassicalSchur
