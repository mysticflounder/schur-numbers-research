/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Rule90Base

/-! A checker for distance lower bounds on the 375-site domain.
See `research/rule90-546/intersection.md`. -/

namespace ClassicalSchur.Rule90

/-- Encode x, y, x+y by x + 1024*y. A packing stores an edge per
20 bits. Branch children cover the free sites and alternative colours. -/
inductive Cert
  | pack (data : ℕ)
  | branch (edge : ℕ) (children : List Cert)

namespace Radius

abbrev Word := ℕ → Fin 5

def inside (x : ℕ) : Bool :=
  decide (1 ≤ x ∧ x ≤ 544 ∧ (x % 8 = 0 ∨ 4 ≤ x % 8 ∨ (x % 8 = 1 ∧ x ≤ 280)))

theorem inside_spec (x : ℕ) : inside x = true ↔ x ∈ D := by
  rw [mem_D, inside, decide_eq_true_eq]

def sites (t : ℕ) : List ℕ :=
  let x := t % 1024
  let y := t / 1024
  if x = y then [x, x+y] else [x, y, x+y]

def mask (t : ℕ) : ℕ :=
  let x := t % 1024
  let y := t / 1024
  2^x ||| 2^y ||| 2^(x+y)

def mono (w : Word) (t : ℕ) : Bool :=
  let x := t % 1024
  let y := t / 1024
  inside x && inside y && inside (x+y) && (w x == w y) && (w x == w (x+y))

def Agrees (c w : Word) (s : ℕ) : Prop := ∀ i, s.testBit i = true → c i = w i

def changes (c w : Word) (u : ℕ) : Finset ℕ :=
  D.filter fun x => u.testBit x = false ∧ c x ≠ w x

theorem mem_sites {t i : ℕ} :
    i ∈ sites t ↔ i = t%1024 ∨ i = t/1024 ∨ i = t%1024 + t/1024 := by
  unfold sites
  dsimp only
  split <;> simp_all

theorem hit {t i : ℕ} (hi : i ∈ sites t) : (mask t).testBit i = true := by
  simp only [mask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  rw [mem_sites] at hi
  rcases hi with h | h | h <;> simp [h]

theorem demand {c w : Word} {s t : ℕ} (hc : Proper D c)
    (ha : Agrees c w s) (hm : mono w t = true) :
    ∃ i ∈ sites t, i ∈ changes c w s := by
  simp only [mono, Bool.and_eq_true, inside_spec, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨hx, hy⟩, hz⟩, hxy⟩, hxz⟩ := hm
  by_contra! none
  have same (i : ℕ) (hin : i ∈ sites t) (hd : i ∈ D) : c i = w i := by
    by_cases h : s.testBit i = true
    · exact ha i h
    by_contra ne
    exact none i hin (Finset.mem_filter.mpr ⟨hd, by simp [h], ne⟩)
  apply hc _ hx _ hy hz
  · rw [same _ (mem_sites.mpr (.inl rfl)) hx, same _ (mem_sites.mpr (.inr (.inl rfl))) hy, hxy]
  · rw [same _ (mem_sites.mpr (.inl rfl)) hx, same _ (mem_sites.mpr (.inr (.inr rfl))) hz, hxz]

/-- Only pinned sites may be shared by the packed edges. -/
def packing (w : Word) (s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, u, data =>
    let t := data % 1048576
    mono w t && ((mask t &&& u) == (mask t &&& s)) &&
      packing w s n (u ||| mask t) (data / 1048576)

theorem packing_sound {c w : Word} {s : ℕ} (hc : Proper D c) (ha : Agrees c w s)
    (n u data : ℕ) (h : packing w s n u data = true) : n ≤ (changes c w u).card := by
  induction n generalizing u data with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [packing, Bool.and_eq_true, beq_iff_eq] at h
    let t := data % 1048576
    obtain ⟨⟨hm, he⟩, hn⟩ := h
    obtain ⟨i, hi, hd⟩ := demand hc ha hm
    have bit : (mask t).testBit i = true := hit hi
    obtain ⟨di, si, ne⟩ := Finset.mem_filter.mp hd
    have ui : u.testBit i = false := by
      have hb := congrArg (fun b : ℕ => b.testBit i) he
      change (mask t &&& u).testBit i = (mask t &&& s).testBit i at hb
      simpa only [Nat.testBit_and, bit, si, Bool.true_and] using hb
    have sub : changes c w (u ||| mask t) ⊂ changes c w u := by
      constructor
      · intro j hj
        simp [changes, Nat.testBit_or] at hj ⊢
        exact ⟨hj.1, hj.2.1.1, hj.2.2⟩
      · intro bad
        have mem := bad (show i ∈ changes c w u from Finset.mem_filter.mpr ⟨di,ui,ne⟩)
        simp [changes, Nat.testBit_or, bit] at mem
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih _ _ hn) (Finset.card_lt_card sub))

def colours : List (Fin 5) := [0, 1, 2, 3, 4]

def moves (w : Word) (s t : ℕ) : List (ℕ × Fin 5) :=
  (sites t).flatMap fun i =>
    if s.testBit i then []
    else (colours.filter fun j => j != w i).map (fun j => (i, j))

def allKids (p : ℕ × Fin 5 → Cert → Bool) :
    List (ℕ × Fin 5) → List Cert → Bool
  | [], [] => true
  | a::as, b::bs => p a b && allKids p as bs
  | _, _ => false

theorem allKids_mem {p : ℕ × Fin 5 → Cert → Bool}
    {as : List (ℕ × Fin 5)} {bs : List Cert} {a : ℕ × Fin 5}
    (h : allKids p as bs = true) (hm : a ∈ as) : ∃ b, p a b = true := by
  induction as generalizing bs with
  | nil => simp at hm
  | cons x xs ih =>
    cases bs with
    | nil => simp [allKids] at h
    | cons b bs =>
      simp only [allKids, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨b, h.1⟩
      · exact ih h.2 hm

def paint (w : Word) (i : ℕ) (j : Fin 5) : Word := fun k => if k = i then j else w k

def check : ℕ → Word → ℕ → Cert → Bool
  | 0, _, _, _ => true
  | n+1, w, s, .pack data => packing w s (n+1) s data
  | n+1, w, s, .branch t kids =>
    mono w t && allKids (fun a b =>
      check n (paint w a.1 a.2) (s ||| 2^a.1) b) (moves w s t) kids

theorem step {c w : Word} {s x : ℕ} (ha : Agrees c w s) (hx : x ∈ changes c w s) :
    Agrees c (paint w x (c x)) (s ||| 2^x) ∧
    changes c (paint w x (c x)) (s ||| 2^x) ⊂ changes c w s := by
  constructor
  · intro i hi
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    by_cases h : i = x
    · simp [paint, h]
    · simpa [paint, h] using ha i (hi.resolve_right (Ne.symm h))
  constructor
  · intro i hi
    by_cases h : i = x
    · simp [paint, changes, h] at hi
    · simpa [changes, paint, Nat.testBit_or, Nat.testBit_two_pow, h, Ne.symm h] using hi
  · intro sub
    have h := sub hx
    simp [paint, changes] at h

theorem check_sound {c : Word} (hc : Proper D c) (n : ℕ) (w : Word) (s : ℕ) (b : Cert)
    (ha : Agrees c w s) (ok : check n w s b = true) : n ≤ (changes c w s).card := by
  induction n generalizing w s b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases b with
    | pack data => exact packing_sound hc ha _ _ data ok
    | branch t children =>
      simp only [check, Bool.and_eq_true] at ok
      obtain ⟨x, hs, hx⟩ := demand hc ha ok.1
      have hm : (x, c x) ∈ moves w s t := by
        obtain ⟨_, hu, ne⟩ := Finset.mem_filter.mp hx
        have colours_mem : ∀ j, j ∈ colours := by decide
        apply List.mem_flatMap.mpr
        refine ⟨x, hs, ?_⟩
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map.mpr ⟨c x, List.mem_filter.mpr ⟨colours_mem _, by simp [ne]⟩, rfl⟩
      obtain ⟨b, hb⟩ := allKids_mem ok.2 hm
      obtain ⟨agree, sub⟩ := step ha hx
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih _ _ b agree hb) (Finset.card_lt_card sub))

end Radius
end ClassicalSchur.Rule90
