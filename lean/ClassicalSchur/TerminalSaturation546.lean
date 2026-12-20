/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Reflection546Force
import Mathlib

/-!
# Saturating a colour class at 546

Recolouring into a fixed colour preserves properness whenever there is no
blocker. The terminal-colour saturation preserves every original split.
Ordered saturation of the remaining colours need not preserve those
nonterminal splits, but preserves all terminal sites.
-/

namespace ClassicalSchur.TerminalSaturation546
open MixedPairCore
open Finset

abbrev Word := Nat → Fin 6

def sites (c : Word) (p : Fin 6) : Finset Nat :=
  (Icc 1 546).filter fun x => c x = p

@[simp] theorem mem_sites {c : Word} {p : Fin 6} {x : Nat} :
    x ∈ sites c p ↔ 1 ≤ x ∧ x ≤ 546 ∧ c x = p := by
  simp [sites, and_assoc]

/-- All three ways in which adding one new site can make a Schur triple. -/
def Blocked (c : Word) (p : Fin 6) (z : Nat) : Prop :=
  (∃ a ∈ sites c p, ∃ b ∈ sites c p, a + b = z) ∨
  (∃ a ∈ sites c p, ∃ b ∈ sites c p, a + z = b) ∨
  2 * z ∈ sites c p

def put (c : Word) (p : Fin 6) (z : Nat) : Word :=
  fun x => if x = z then p else c x

theorem blocked_mono {c d : Word} {p : Fin 6} {z : Nat}
    (h : ∀ x, c x = p → d x = p) (hb : Blocked c p z) :
    Blocked d p z := by
  have hs : sites c p ⊆ sites d p := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := mem_sites.mp hx
    exact mem_sites.mpr ⟨h1,h2,h x h3⟩
  rcases hb with ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩ | hb
  · exact Or.inl ⟨a,hs ha,b,hs hb,he⟩
  · exact Or.inr (Or.inl ⟨a,hs ha,b,hs hb,he⟩)
  · exact Or.inr (Or.inr (hs hb))

/-- Removing a site from its old colour and adding it to a colour with no
blocker creates no monochromatic triple. -/
theorem proper_put {c : Word} {p : Fin 6} {z : Nat} (hc : Proper 546 c)
    (hz : 1 ≤ z) (hz' : z ≤ 546) (hb : ¬ Blocked c p z) :
    Proper 546 (put c p z) := by
  intro x y hx hy hxy h
  have hmem {t : Nat} (ht : 1 ≤ t) (ht' : t ≤ 546) (hne : t ≠ z)
      (he : put c p z t = p) : t ∈ sites c p :=
    mem_sites.mpr ⟨ht,ht',by simpa [put,hne] using he⟩
  by_cases ex : x = z
  · have ep : put c p z x = p := by simp [put,ex]
    have ey : put c p z y = p := h.1.symm.trans ep
    have ez : put c p z (x+y) = p := h.2.symm.trans ey
    by_cases eyz : y = z
    · apply hb
      right; right
      have hm := hmem (t := x+y) (by omega) hxy (by omega) ez
      rwa [show x+y = 2*z by omega] at hm
    · exact hb (Or.inr (Or.inl ⟨y,hmem hy (by omega) eyz ey,
        x+y,hmem (by omega) hxy (by omega) ez,by omega⟩))
  by_cases ey : y = z
  · have ep : put c p z y = p := by simp [put,ey]
    exact hb (Or.inr (Or.inl ⟨x,hmem hx (by omega) ex (h.1.trans ep),
      x+y,hmem (by omega) hxy (by omega) (h.2.symm.trans ep),by omega⟩))
  by_cases ez : x+y = z
  · have ep : put c p z (x+y) = p := by simp [put,ez]
    exact hb (Or.inl ⟨x,hmem hx (by omega) ex (h.1.trans (h.2.trans ep)),
      y,hmem hy (by omega) ey (h.2.trans ep),ez⟩)
  exact hc x y hx hy hxy (by simpa [put,ex,ey,ez] using h)

/-- A single pass is sufficient: a blocker survives all subsequent additions
to the same class. The statement also specifies exactly which edits are allowed. -/
theorem saturate_list (xs : List Nat) (p : Fin 6) (c : Word)
    (hc : Proper 546 c) (hxs : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 546) :
    ∃ d : Word, Proper 546 d ∧
      (∀ x, c x = p → d x = p) ∧
      (∀ x, d x = c x ∨ d x = p) ∧
      (∀ x, x ∉ xs → d x = c x) ∧
      (∀ x ∈ xs, d x = p ∨ Blocked d p x) := by
  classical
  induction xs generalizing c with
  | nil =>
    exact ⟨c,hc,fun _ h => h,fun _ => Or.inl rfl,fun _ _ => rfl,by simp⟩
  | cons z xs ih =>
    have hz := hxs z (by simp)
    have htail : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 546 :=
      fun x hx => hxs x (by simp [hx])
    by_cases h : c z = p ∨ Blocked c p z
    · obtain ⟨d,hd,hkeep,hedit,hout,hsat⟩ := ih c hc htail
      refine ⟨d,hd,hkeep,hedit,fun x hx => hout x (fun hm => hx (by simp [hm])),?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.elim (fun h => Or.inl (hkeep x h))
          (fun h => Or.inr (blocked_mono hkeep h))
      · exact hsat x hx
    · have hn : ¬ Blocked c p z := fun hb => h (Or.inr hb)
      let e := put c p z
      have he : Proper 546 e := proper_put hc hz.1 hz.2 hn
      have hek (x : Nat) (hx : c x = p) : e x = p := by simp [e,put,hx]
      obtain ⟨d,hd,hkeep,hedit,hout,hsat⟩ := ih e he htail
      refine ⟨d,hd,fun x hx => hkeep x (hek x hx),?_,?_,?_⟩
      · intro x
        rcases hedit x with heq | heq
        · by_cases hx : x = z
          · exact Or.inr (by simpa [e,put,hx] using heq)
          · exact Or.inl (by simpa [e,put,hx] using heq)
        · exact Or.inr heq
      · intro x hx
        have hne : x ≠ z := fun heq => hx (by simp [heq])
        have hnt : x ∉ xs := fun hm => hx (by simp [hm])
        simpa [e,put,hne] using hout x hnt
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (hkeep x (by simp [e,put]))
        · exact hsat x hx

def Saturated (c : Word) : Prop :=
  ∀ z, 1 ≤ z → z ≤ 546 → c z = c 546 ∨ Blocked c (c 546) z

/-- Every proper word has a saturated terminal representative. Every old
split remains a split, but new splits may be created. -/
theorem terminal_representative {c : Word} (hc : Proper 546 c) :
    ∃ d : Word, Proper 546 d ∧ d 546 = c 546 ∧ Saturated d ∧
      sites c (c 546) ⊆ sites d (d 546) ∧
      ObstructionClosure546.mixedLabels c ⊆ ObstructionClosure546.mixedLabels d := by
  obtain ⟨d,hd,hkeep,hedit,_,hsat⟩ :=
    saturate_list (List.range' 1 546) (c 546) c hc (by
      intro x hx
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp hx
      omega)
  have hL := hkeep 546 rfl
  refine ⟨d,hd,hL,?_,?_,?_⟩
  · intro z hz hz'
    rw [hL]
    exact hsat z (List.mem_range'.mpr ⟨z-1,by omega,by omega⟩)
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := mem_sites.mp hx
    exact mem_sites.mpr ⟨h1,h2,(hkeep x h3).trans hL.symm⟩
  · intro x hx
    obtain ⟨h1,h2,hm⟩ := ObstructionClosure546.mem_mixedLabels.mp hx
    apply ObstructionClosure546.mem_mixedLabels.mpr
    refine ⟨h1,h2,?_⟩
    intro he
    have hnot : d x ≠ c 546 := by
      intro ht
      apply hd x (546-x) h1 (by omega) (by omega)
      exact ⟨he,by rw [show x+(546-x)=546 by omega, hL, ← he, ht]⟩
    have hx' := (hedit x).resolve_right hnot
    have hy' := (hedit (546-x)).resolve_right (fun h => hnot (he.trans h))
    exact hm (hx'.symm.trans (he.trans hy'))

/-- Blocking 364 with neither centre terminal has a smaller terminal anchor
in 1..181 other than 91, with one of its two candidate partners. -/
theorem centre364_anchor {c : Word} (hc : Proper 546 c) (hs : Saturated c)
    (ha : c 182 ≠ c 546) (hb : c 364 ≠ c 546) :
    ∃ a : Nat, 1 ≤ a ∧ a ≤ 181 ∧ a ≠ 91 ∧ c a = c 546 ∧
      (c (364-a) = c 546 ∨ c (364+a) = c 546) := by
  have h := (hs 364 (by decide) (by decide)).resolve_left hb
  have h273 : c 273 ≠ c 546 := by
    intro he
    exact hc 273 273 (by decide) (by decide) (by decide) ⟨rfl,he⟩
  have h455 : c 91 = c 546 → c 455 ≠ c 546 := by
    intro h1 h2
    exact hc 91 455 (by decide) (by decide) (by decide) ⟨h1.trans h2.symm,h2⟩
  rcases h with ⟨a,ha',b,hb',he⟩ | ⟨a,ha',b,hb',he⟩ | he
  · obtain ⟨a1,a2,ac⟩ := mem_sites.mp ha'
    obtain ⟨b1,b2,bc⟩ := mem_sites.mp hb'
    have small (u v : Nat) (hu : 1 ≤ u) (huv : u ≤ v)
        (huv' : u+v=364) (uc : c u=c 546) (vc : c v=c 546) :
        ∃ a : Nat, 1 ≤ a ∧ a ≤ 181 ∧ a ≠ 91 ∧ c a = c 546 ∧
          (c (364-a) = c 546 ∨ c (364+a) = c 546) := by
      have hn : u ≠ 182 := fun h => ha (h ▸ uc)
      refine ⟨u,hu,by omega,?_,uc,Or.inl (by rwa [show 364-u=v by omega])⟩
      intro hu'
      have hv : v = 273 := by omega
      exact h273 (hv ▸ vc)
    rcases Nat.le_total a b with hab | hba
    · exact small a b a1 hab he ac bc
    · exact small b a b1 hba (by omega) bc ac
  · obtain ⟨a1,a2,ac⟩ := mem_sites.mp ha'
    obtain ⟨b1,b2,bc⟩ := mem_sites.mp hb'
    have hn : a ≠ 182 := fun h => ha (h ▸ ac)
    refine ⟨a,a1,by omega,?_,ac,Or.inr (by rwa [show 364+a=b by omega])⟩
    intro h91
    have h455' : b = 455 := by omega
    exact h455 (h91 ▸ ac) (h455' ▸ bc)
  · have := (mem_sites.mp he).2.1
    omega

/-- Every site in a later colour has a blocker in each earlier colour. -/
def Ordered (c : Word) : List (Fin 6) → Prop
  | [] => True
  | p :: ps =>
    (∀ z, 1 ≤ z → z ≤ 546 → c z ∈ ps → Blocked c p z) ∧ Ordered c ps

/-- Saturate a palette in order, without changing any site originally outside
the palette. This does not assert preservation of the original split support. -/
theorem ordered_representative (ps : List (Fin 6)) (c : Word)
    (hn : ps.Nodup) (hc : Proper 546 c) :
    ∃ d : Word, Proper 546 d ∧ Ordered d ps ∧
      (∀ x, c x ∉ ps → d x = c x) := by
  classical
  induction ps generalizing c with
  | nil => exact ⟨c,hc,trivial,fun _ _ => rfl⟩
  | cons p ps ih =>
    have hn' := List.nodup_cons.mp hn
    let xs := (List.range' 1 546).filter (fun z => decide (c z ∈ ps))
    have hxs (z : Nat) (hz : z ∈ xs) : 1 ≤ z ∧ z ≤ 546 := by
      have hm := (List.mem_filter.mp hz).1
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp hm
      omega
    obtain ⟨e,he,_,hedit,hout,hsat⟩ := saturate_list xs p c hc hxs
    obtain ⟨d,hd,hord,hout'⟩ := ih e hn'.2 he
    have hp (z : Nat) (hz : e z = p) : d z = p := by
      have hnp : e z ∉ ps := by simpa [hz] using hn'.1
      exact (hout' z hnp).trans hz
    refine ⟨d,hd,⟨?_,hord⟩,?_⟩
    · intro z hz hz' hdz
      have hez : e z ∈ ps := by
        by_contra hnz
        exact hnz (by simpa [hout' z hnz] using hdz)
      have hcz : c z ∈ ps := by
        rcases hedit z with heq | heq
        · rwa [← heq]
        · exact False.elim (hn'.1 (heq ▸ hez))
      have hzx : z ∈ xs :=
        List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨z-1,by omega,by omega⟩,
          decide_eq_true hcz⟩
      rcases hsat z hzx with h | hb
      · exact False.elim (hn'.1 (h ▸ hez))
      · exact blocked_mono hp hb
    · intro z hz
      have hz' : c z ∉ ps := fun hm => hz (by simp [hm])
      have hzx : z ∉ xs := by
        intro hm
        exact hz' (of_decide_eq_true (List.mem_filter.mp hm).2)
      have hez := hout z hzx
      exact (hout' z (by rwa [hez])).trans hez

end ClassicalSchur.TerminalSaturation546
