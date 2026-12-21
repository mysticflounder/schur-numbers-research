/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ColouringRules

/-! A four-force obstruction from 29 specified sites. Colours 0–5 here
correspond to registry colours 1–6. All other sites are unconstrained. -/

namespace ClassicalSchur.SparsePins29

/-- The 29 literal pins, in zero-based palette labels. -/
def Pins (c : ℕ → Fin 6) : Prop :=
  c 16 = 0 ∧ c 177 = 0 ∧
  c 38 = 1 ∧ c 41 = 1 ∧ c 57 = 1 ∧ c 215 = 1 ∧ c 322 = 1 ∧
  c 157 = 2 ∧ c 173 = 2 ∧ c 193 = 2 ∧ c 203 = 2 ∧ c 206 = 2 ∧ c 344 = 2 ∧
  c 158 = 3 ∧ c 175 = 3 ∧ c 180 = 3 ∧ c 188 = 3 ∧
  c 161 = 4 ∧ c 199 = 4 ∧ c 202 = 4 ∧ c 218 = 4 ∧ c 268 = 4 ∧ c 269 = 4 ∧
  c 169 = 5 ∧ c 185 = 5 ∧ c 191 = 5 ∧ c 194 = 5 ∧ c 197 = 5 ∧ c 340 = 5

/-- A monochromatic pair blocks its sum, including a repeated summand. -/
theorem blocks_sum {c : ℕ → Fin 6} (hc : SchurColoring 537 c)
    (a b z : ℕ) (p : Fin 6) (ha : 0 < a) (hb : 0 < b)
    (hz : a+b=z) (hzbound : z ≤ 537) (hca : c a = p) (hcb : c b = p) :
    c z ≠ p := by
  intro h
  have hpair : c a = c b := hca.trans hcb.symm
  have hblocked := hc a b ha hb (by omega) hpair
  apply hblocked
  simpa [hz, hca] using h

/-- No proper colouring through 537 agrees with the 29 literal pins. -/
theorem no_coloring_537 (c : ℕ → Fin 6) (hc : SchurColoring 537 c)
    (hp : Pins c) : False := by
  rcases hp with ⟨h16,h177,h38,h41,h57,h215,h322,h157,h173,h193,h203,h206,h344,
    h158,h175,h180,h188,h161,h199,h202,h218,h268,h269,h169,h185,h191,h194,h197,h340⟩
  have h363_1 := blocks_sum hc 41 322 363 1 (by omega) (by omega) (by omega) (by omega) h41 h322
  have h363_2 := blocks_sum hc 157 206 363 2 (by omega) (by omega) (by omega) (by omega) h157 h206
  have h363_3 := blocks_sum hc 175 188 363 3 (by omega) (by omega) (by omega) (by omega) h175 h188
  have h363_4 := blocks_sum hc 161 202 363 4 (by omega) (by omega) (by omega) (by omega) h161 h202
  have h363_5 := blocks_sum hc 169 194 363 5 (by omega) (by omega) (by omega) (by omega) h169 h194
  have h363 : c 363 = 0 := by
    generalize he : c 363 = x at *
    fin_cases x <;> simp_all
  have h360_1 := blocks_sum hc 38 322 360 1 (by omega) (by omega) (by omega) (by omega) h38 h322
  have h360_2 := blocks_sum hc 157 203 360 2 (by omega) (by omega) (by omega) (by omega) h157 h203
  have h360_3 := blocks_sum hc 180 180 360 3 (by omega) (by omega) (by omega) (by omega) h180 h180
  have h360_4 := blocks_sum hc 161 199 360 4 (by omega) (by omega) (by omega) (by omega) h161 h199
  have h360_5 := blocks_sum hc 169 191 360 5 (by omega) (by omega) (by omega) (by omega) h169 h191
  have h360 : c 360 = 0 := by
    generalize he : c 360 = x at *
    fin_cases x <;> simp_all
  have h379_0 := blocks_sum hc 16 363 379 0 (by omega) (by omega) (by omega) (by omega) h16 h363
  have h379_1 := blocks_sum hc 57 322 379 1 (by omega) (by omega) (by omega) (by omega) h57 h322
  have h379_2 := blocks_sum hc 173 206 379 2 (by omega) (by omega) (by omega) (by omega) h173 h206
  have h379_4 := blocks_sum hc 161 218 379 4 (by omega) (by omega) (by omega) (by omega) h161 h218
  have h379_5 := blocks_sum hc 185 194 379 5 (by omega) (by omega) (by omega) (by omega) h185 h194
  have h379 : c 379 = 3 := by
    generalize he : c 379 = x at *
    fin_cases x <;> simp_all
  have h537_0 := blocks_sum hc 177 360 537 0 (by omega) (by omega) (by omega) (by omega) h177 h360
  have h537_1 := blocks_sum hc 215 322 537 1 (by omega) (by omega) (by omega) (by omega) h215 h322
  have h537_2 := blocks_sum hc 193 344 537 2 (by omega) (by omega) (by omega) (by omega) h193 h344
  have h537_4 := blocks_sum hc 268 269 537 4 (by omega) (by omega) (by omega) (by omega) h268 h269
  have h537_5 := blocks_sum hc 197 340 537 5 (by omega) (by omega) (by omega) (by omega) h197 h340
  have h537 : c 537 = 3 := by
    generalize he : c 537 = x at *
    fin_cases x <;> simp_all
  exact blocks_sum hc 158 379 537 3 (by omega) (by omega) (by omega) (by omega) h158 h379 h537

/-- Restriction and any single global colour permutation preserve the obstruction. -/
theorem no_coloring_aligned {N : ℕ} (hN : 537 ≤ N) (c : ℕ → Fin 6)
    (hc : SchurColoring N c) (π : Equiv.Perm (Fin 6))
    (hp : Pins (π ∘ c)) : False := by
  exact no_coloring_537 (π ∘ c) ((hc.mono hN).comp_perm π) hp

end ClassicalSchur.SparsePins29
