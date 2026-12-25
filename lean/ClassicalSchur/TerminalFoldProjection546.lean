/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ClassicalSchur.MixedPairCore

/-! Project complementary pairs onto their low sites. -/

namespace ClassicalSchur.TerminalFoldProjection546

open MixedPairCore

/-- A surviving folded triple forces three high terminal sites counted with
multiplicity. The scale can be any length above 161. -/
theorem high_terminal_triple {n : Nat} {w : Nat → Fin 6} (hn : 161 < n)
    (hw : Proper n w) (hf : NoFive)
    (hlo : ∀ i, 0 < i → i ≤ n/2 → w i ≠ w n)
    (hsym : ∀ i, 0 < i → i < n → w i ≠ w n →
      w (n-i) ≠ w n → w i = w (n-i)) :
    ∃ a b z : Nat, n/2 < a ∧ a < n ∧ n/2 < b ∧ b < n ∧ n/2 < z ∧ z < n ∧ z ≤ 161 ∧
      a + b + z = 2*n ∧ w a = w n ∧ w b = w n ∧ w z = w n := by
  let d (i : Nat) := w (rep n i)
  have lo (i : Nat) (hi : i ≤ n/2) : d i = w i := by
    simp [d, rep, Nat.min_eq_left (show i ≤ n-i by omega)]
  have flip (i : Nat) (hi : i < n) : d (n-i) = d i := by
    simp only [d, rep, show n-(n-i) = i by omega, Nat.min_comm]
  have low (i : Nat) (h1 : 0 < i) (h2 : i ≤ n/2) : w i ≠ w n := hlo i h1 h2
  have read (i : Nat) (h1 : 0 < i) (h2 : i < n) (hc' : w i ≠ w n) : d i = w i := by
    by_cases hi : i ≤ n/2
    · exact lo _ hi
    · rw [← flip i h2, lo _ (by omega)]
      exact (hsym i h1 h2 hc' (low _ (by omega) (by omega))).symm
  have hit (i : Nat) (h1 : 0 < i) (h2 : i ≤ 161) : Available n w (pull n 1 i) (d i) := by
    simp only [pull, Nat.one_mul, Nat.mod_eq_of_lt (show i < n by omega)]
    have hmin := rep_bounds (n := n) h1 (show i < n by omega)
    exact ⟨low _ hmin.1 (by unfold rep; omega), Or.inl rfl⟩
  obtain ⟨x,y,hx,hy,hxy,he,hf'⟩ := pull_mono hf hit
  let z := x+y
  have hz : z < n := by dsimp [z]; omega
  have zpos : 0 < z := by dsimp [z]; omega
  have reflectLeft (hy' : w y ≠ w n) (ha' : w (n-x) ≠ w n)
      (hz' : w (n-z) ≠ w n) : False := by
    have hs : n-z+y = n-x := by dsimp [z]; omega
    apply hw (n-z) y (by omega) hy (by omega)
    rw [hs, ← read _ (by omega) (by omega) hz', ← read _ hy (by omega) hy',
      ← read _ (by omega) (by omega) ha', flip z hz, flip x (by omega)]
    exact ⟨hf'.symm, he.symm⟩
  have reflectRight (hx' : w x ≠ w n) (hb' : w (n-y) ≠ w n)
      (hz' : w (n-z) ≠ w n) : False := by
    have hs : n-z+x = n-y := by dsimp [z]; omega
    apply hw (n-z) x (by omega) hx (by omega)
    rw [hs, ← read _ (by omega) (by omega) hz', ← read _ hx (by omega) hx',
      ← read _ (by omega) (by omega) hb', flip z hz, flip y (by omega)]
    exact ⟨(he.trans hf').symm, he⟩
  have xlow : x ≤ n/2 := by
    apply Classical.byContradiction
    intro h
    exact reflectLeft (low _ hy (by omega)) (low _ (by omega) (by omega))
      (low _ (by omega) (by dsimp [z]; omega))
  have ylow : y ≤ n/2 := by
    apply Classical.byContradiction
    intro h
    exact reflectRight (low _ hx (by omega)) (low _ (by omega) (by omega))
      (low _ (by omega) (by dsimp [z]; omega))
  have zterm : w z = w n := by
    apply Classical.byContradiction
    intro h
    apply hw x y hx hy (by omega)
    rw [← lo x xlow, ← lo y ylow, ← read z zpos hz h]
    exact ⟨he,hf'⟩
  have zhigh : n/2 < z := by
    apply Classical.byContradiction
    intro hl
    exact low _ zpos (by omega) zterm
  have con : w (n-z) ≠ w n := low _ (by omega) (by omega)
  have aterm : w (n-x) = w n := by
    apply Classical.byContradiction
    intro h
    exact reflectLeft (low _ hy ylow) h con
  have bterm : w (n-y) = w n := by
    apply Classical.byContradiction
    intro h
    exact reflectRight (low _ hx xlow) h con
  have ahigh : n/2 < n-x := by
    apply Classical.byContradiction
    intro h
    exact low _ (by omega) (by omega) aterm
  have bhigh : n/2 < n-y := by
    apply Classical.byContradiction
    intro h
    exact low _ (by omega) (by omega) bterm
  exact ⟨n-x,n-y,z,ahigh,by omega,bhigh,by omega,zhigh,hz,hxy,
    by dsimp [z]; omega,aterm,bterm,zterm⟩

/-- Restrict to multiples of a divisor of 546. In the absence of low
terminal sites and nonterminal splits, the high terminal triple lies
entirely in the progression. -/
theorem high_terminal_triple_on_multiples {d n : Nat} {c : Nat → Fin 6}
    (hd : 0 < d) (hn : 161 < n) (hnd : d*n = 546)
    (hc : Proper 546 c) (hf : NoFive)
    (hlo : ∀ i, 0 < i → i ≤ 273 → d ∣ i → c i ≠ c 546)
    (hsym : ∀ i, 0 < i → i < 546 → d ∣ i → c i ≠ c 546 →
      c (546-i) ≠ c 546 → c i = c (546-i)) :
    ∃ a b z : Nat, 273 < a ∧ a < 546 ∧ 273 < b ∧ b < 546 ∧ 273 < z ∧ z < 546 ∧
      z ≤ d*161 ∧
      a + b + z = 1092 ∧ d ∣ a ∧ d ∣ b ∧ d ∣ z ∧
      c a = c 546 ∧ c b = c 546 ∧ c z = c 546 := by
  let w (i : Nat) := c (d*i)
  have hdpos {i : Nat} (hi : 0 < i) : 0 < d*i := Nat.mul_pos hd hi
  have hdlt {i : Nat} (hi : i < n) : d*i < 546 := by
    simpa only [hnd] using Nat.mul_lt_mul_of_pos_left hi hd
  have hw : Proper n w := by
    intro x y hx hy hxy
    have hle : d*(x+y) ≤ 546 := by
      simpa only [hnd] using Nat.mul_le_mul_left d hxy
    have hsum : d*x+d*y ≤ 546 := by simpa only [Nat.mul_add] using hle
    simpa only [w, Nat.mul_add] using hc (d*x) (d*y) (hdpos hx) (hdpos hy) hsum
  have wlo (i : Nat) (hpos : 0 < i) (hi : i ≤ n/2) : w i ≠ w n := by
    have h : d*i + d*i ≤ 546 := by
      simpa only [Nat.mul_add, hnd] using Nat.mul_le_mul_left d (show i+i ≤ n by omega)
    simpa only [w, hnd] using hlo (d*i) (hdpos hpos) (by omega) ⟨i, rfl⟩
  have wsym (i : Nat) (hpos : 0 < i) (hi : i < n)
      (ha : w i ≠ w n) (hb : w (n-i) ≠ w n) : w i = w (n-i) := by
    simp only [w, Nat.mul_sub_left_distrib, hnd] at ha hb ⊢
    exact hsym (d*i) (hdpos hpos) (hdlt hi) ⟨i, rfl⟩ ha hb
  have high {i : Nat} (hi : n/2 < i) : 273 < d*i := by
    have h : 546 < d*i + d*i := by
      simpa only [Nat.mul_add, hnd] using
        Nat.mul_lt_mul_of_pos_left (show n < i+i by omega) hd
    omega
  obtain ⟨a, b, z, ha, ha', hb, hb', hz, hz', hz'', he, ca, cb, cz⟩ :=
    high_terminal_triple hn hw hf wlo wsym
  have hsum : d*a + d*b + d*z = 1092 := by
    rw [← Nat.mul_add, ← Nat.mul_add, he, Nat.mul_left_comm, hnd]
  exact ⟨d*a, d*b, d*z, high ha, hdlt ha', high hb, hdlt hb', high hz, hdlt hz',
    Nat.mul_le_mul_left d hz'', hsum, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨z, rfl⟩,
    by simpa only [w, hnd] using ca,
    by simpa only [w, hnd] using cb, by simpa only [w, hnd] using cz⟩

/-- Late terminal multiples of three force an additional split on that
progression, conditional on the five-colour bound. -/
theorem nonterminal_thirds_split_of_late {c : Nat → Fin 6}
    (hc : Proper 546 c) (hf : NoFive)
    (hlate : ∀ i, 0 < i → i < 546 → 3 ∣ i → c i = c 546 → 366 ≤ i) :
    ∃ i, 0 < i ∧ i < 546 ∧ 3 ∣ i ∧ c i ≠ c 546 ∧
      c (546-i) ≠ c 546 ∧ c i ≠ c (546-i) := by
  apply Classical.byContradiction
  intro h
  obtain ⟨a, b, z, ha, ha', hb, hb', hz, hz', _, he, da, db, dz, ca, cb, cz⟩ :=
    high_terminal_triple_on_multiples (d := 3) (n := 182)
      (by decide) (by decide) (by decide) hc hf
      (by
        intro i hip hil di ct
        have := hlate i hip (by omega) di ct
        omega)
      (by
        intro i hip hi di ca cb
        apply Classical.byContradiction
        intro hs
        exact h ⟨i, hip, hi, di, ca, cb, hs⟩)
  have := hlate a (by omega) ha' da ca
  have := hlate b (by omega) hb' db cb
  have := hlate z (by omega) hz' dz cz
  omega

end ClassicalSchur.TerminalFoldProjection546
