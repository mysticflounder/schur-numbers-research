/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalSaturation546

/-! Cardinal bounds for a saturated terminal class. -/

namespace ClassicalSchur.TerminalSaturation546
open Finset MixedPairCore

def sums (A : Finset Nat) : Finset Nat :=
  (A ×ˢ A).image fun q => q.1 + q.2

def gap (a b : Nat) : Nat := max a b - min a b

def gaps (A : Finset Nat) : Finset Nat :=
  ((A ×ˢ A).image fun q => gap q.1 q.2).erase 0

private theorem gap_comm (a b : Nat) : gap a b = gap b a := by
  simp [gap, max_comm, min_comm]

/-- At most one sum for each unordered pair with repetition. -/
theorem sums_card (A : Finset Nat) :
    2 * (sums A).card ≤ A.card * (A.card + 1) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [sums]
  | @insert a A ha ih =>
    have hsub : sums (insert a A) ⊆ sums A ∪ (insert a A).image (a + ·) := by
      intro z hz
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      change x ∈ insert a A at hx
      change y ∈ insert a A at hy
      rcases mem_insert.mp hx with hx | hx
      · subst x
        exact mem_union_right _ (mem_image_of_mem _ hy)
      · rcases mem_insert.mp hy with hy | hy
        · subst y
          rw [add_comm]
          exact mem_union_right _ (mem_image_of_mem _ (mem_insert_of_mem hx))
        · exact mem_union_left _ (mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩))
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    have hi : ((insert a A).image (a + ·)).card = A.card + 1 := by
      rw [card_image_of_injective _ (add_right_injective a), card_insert_of_notMem ha]
    rw [hi] at hh
    rw [card_insert_of_notMem ha]
    nlinarith

/-- At most one positive gap for each pair of distinct elements. -/
theorem gaps_card (A : Finset Nat) :
    2 * (gaps A).card ≤ A.card * (A.card - 1) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [gaps]
  | @insert a A ha ih =>
    have hsub : gaps (insert a A) ⊆ gaps A ∪ A.image (gap a) := by
      intro z hz
      obtain ⟨hn,hm⟩ := mem_erase.mp hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hm
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      change x ∈ insert a A at hx
      change y ∈ insert a A at hy
      rcases mem_insert.mp hx with hx | hx
      · subst x
        rcases mem_insert.mp hy with hy | hy
        · subst y
          exact False.elim (hn (by simp [gap]))
        · exact mem_union_right _ (mem_image_of_mem _ hy)
      · rcases mem_insert.mp hy with hy | hy
        · subst y
          rw [gap_comm]
          exact mem_union_right _ (mem_image_of_mem _ hx)
        · exact mem_union_left _ (mem_erase.mpr
            ⟨hn,mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩)⟩)
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    have hi : (A.image (gap a)).card ≤ A.card := card_image_le
    rw [card_insert_of_notMem ha]
    by_cases h : A.card = 0
    · have hi' : 2 * (gaps A).card ≤ 0 := by simpa [h] using ih
      have hz : (gaps A).card = 0 := by omega
      have him : (A.image (gap a)).card = 0 := by omega
      simp [h, hz, him] at hh ⊢
      omega
    · have he : A.card - 1 + 1 = A.card := by omega
      have hm : A.card * (A.card - 1) + A.card = A.card * A.card := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, he]
      rw [show A.card + 1 - 1 = A.card by omega]
      nlinarith

/-- Maximality covers [1,546] by terminal sites, sums of sites below 546,
positive gaps and halves. -/
theorem terminal_cover {c : Word} (hs : Saturated c) :
    Icc 1 546 ⊆
      ((sites c (c 546) ∪ sums ((sites c (c 546)).erase 546)) ∪
        gaps (sites c (c 546))) ∪ (sites c (c 546)).image (· / 2) := by
  intro z hz
  obtain ⟨hz1,hz2⟩ := mem_Icc.mp hz
  rcases hs z hz1 hz2 with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_sites.mpr ⟨hz1,hz2,h⟩)))
  rcases h with ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩ | h
  · have ha' := mem_sites.mp ha
    have hb' := mem_sites.mp hb
    have ha0 : a ≠ 546 := by omega
    have hb0 : b ≠ 546 := by omega
    have hm : z ∈ sums ((sites c (c 546)).erase 546) :=
      mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_erase.mpr ⟨ha0,ha⟩,
        mem_erase.mpr ⟨hb0,hb⟩⟩,he⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ hm))
  · have he' : gap a b = z := by unfold gap; omega
    have hm : z ∈ gaps (sites c (c 546)) :=
      mem_erase.mpr ⟨by omega,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he'⟩⟩
    exact mem_union_left _ (mem_union_right _ hm)
  · exact mem_union_right _ (mem_image.mpr ⟨2*z,h,by omega⟩)

/-- The global capacity inequality is independent of Schur and Ramsey bounds. -/
theorem terminal_capacity {c : Word} (hs : Saturated c) :
    546 ≤ (sites c (c 546)).card * ((sites c (c 546)).card + 1) := by
  let A := sites c (c 546)
  have htop : 546 ∈ A := mem_sites.mpr ⟨by decide,by decide,rfl⟩
  have hA : 0 < A.card := card_pos.mpr ⟨_,htop⟩
  have hsums := sums_card (A.erase 546)
  have hgaps := gaps_card A
  rw [card_erase_of_mem htop] at hsums
  have hpred : A.card - 1 + 1 = A.card := by omega
  rw [hpred] at hsums
  have hmul : (A.card - 1) * A.card + A.card = A.card * A.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hpred]
  have hcomm : A.card * (A.card - 1) = (A.card - 1) * A.card := Nat.mul_comm _ _
  rw [hcomm] at hgaps
  have hcover := card_le_card (terminal_cover hs)
  change (Icc (1 : Nat) 546).card ≤
    (((A ∪ sums (A.erase 546)) ∪ gaps A) ∪ A.image (· / 2)).card at hcover
  have hcard : (Icc (1 : Nat) 546).card = 546 := by simp
  rw [hcard] at hcover
  have h1 := card_union_le ((A ∪ sums (A.erase 546)) ∪ gaps A) (A.image (· / 2))
  have h2 := card_union_le (A ∪ sums (A.erase 546)) (gaps A)
  have h3 := card_union_le A (sums (A.erase 546))
  have h4 : (A.image (· / 2)).card ≤ A.card := card_image_le
  change 546 ≤ A.card * (A.card + 1)
  nlinarith

theorem terminal_card_ge_23 {c : Word} (hs : Saturated c) :
    23 ≤ (sites c (c 546)).card := by
  have h := terminal_capacity hs
  by_contra hn
  have hle : (sites c (c 546)).card ≤ 22 := by omega
  have hle' : (sites c (c 546)).card + 1 ≤ 23 := by omega
  have hm := Nat.mul_le_mul hle hle'
  omega

/-- Terminal sites below 546 inject into split labels. -/
theorem terminal_card_le_splits {c : Word} (hc : Proper 546 c) :
    (sites c (c 546)).card ≤ (ObstructionClosure546.mixedLabels c).length + 1 := by
  let A := sites c (c 546)
  let B := A.erase 546
  have htop : 546 ∈ A := mem_sites.mpr ⟨by decide,by decide,rfl⟩
  have hinj : (B.image (rep 546)).card = B.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have ⟨an,am⟩ := mem_erase.mp ha
    have ⟨bn,bm⟩ := mem_erase.mp hb
    obtain ⟨a1,a2,ac⟩ := mem_sites.mp am
    obtain ⟨b1,b2,bc⟩ := mem_sites.mp bm
    unfold rep at he
    by_contra hn
    have hab : a+b=546 := by omega
    exact hc a b a1 b1 (by omega) ⟨ac.trans bc.symm,by rwa [hab]⟩
  have hsub : B.image (rep 546) ⊆ (ObstructionClosure546.mixedLabels c).toFinset := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have ⟨an,am⟩ := mem_erase.mp ha
    obtain ⟨a1,a2,ac⟩ := mem_sites.mp am
    apply List.mem_toFinset.mpr
    exact ClassicalSchur.Reflection546.endpoint_colour_is_mixed hc a1 (by omega) ac
  have hle := card_le_card hsub
  rw [hinj] at hle
  have hb : B.card = A.card - 1 := card_erase_of_mem htop
  rw [hb] at hle
  have card_list (l : List Nat) : l.toFinset.card ≤ l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simpa only [List.toFinset_cons, List.length_cons] using
        (card_insert_le a l.toFinset).trans (Nat.succ_le_succ ih)
  have hlist := card_list (ObstructionClosure546.mixedLabels c)
  change A.card ≤ _
  omega

theorem exists_saturated_ge_22 {c : Word} (hc : Proper 546 c) :
    ∃ d : Word, Proper 546 d ∧ Saturated d ∧
      22 ≤ (ObstructionClosure546.mixedLabels d).length := by
  obtain ⟨d,hd,_,hs,_,_⟩ := terminal_representative hc
  exact ⟨d,hd,hs,by
    have h1 := terminal_card_ge_23 hs
    have h2 := terminal_card_le_splits hd
    omega⟩

/-- An exclusion at the saturated frontier suffices for the entire upper bound,
not merely the higher split row. -/
theorem no_proper_of_saturated_exclusion
    (hex : ∀ d : Word, Proper 546 d → Saturated d →
      22 ≤ (ObstructionClosure546.mixedLabels d).length → False)
    (c : Word) : ¬ Proper 546 c := by
  intro hc
  obtain ⟨d,hd,hs,hn⟩ := exists_saturated_ge_22 hc
  exact hex d hd hs hn

/-- Ordered saturation can be carried out after the terminal normalization.
The order may be any list of distinct colours excluding the terminal colour. -/
theorem exists_ordered_saturated_ge_22 {c : Word} (hc : Proper 546 c)
    (ps : List (Fin 6)) (hn : ps.Nodup) (hL : c 546 ∉ ps) :
    ∃ d : Word, Proper 546 d ∧ Saturated d ∧ Ordered d ps ∧
      d 546 = c 546 ∧ 22 ≤ (ObstructionClosure546.mixedLabels d).length := by
  obtain ⟨e,he,heL,hs,_,_⟩ := terminal_representative hc
  obtain ⟨d,hd,hord,hout⟩ := ordered_representative ps e hn he
  have hk (z : Nat) (hz : e z = e 546) : d z = e 546 :=
    (hout z (by rwa [hz,heL])).trans hz
  have hdL := hk 546 rfl
  have hs' : Saturated d := by
    intro z hz hz'
    rw [hdL]
    rcases hs z hz hz' with heq | hb
    · exact Or.inl (hk z heq)
    · exact Or.inr (blocked_mono hk hb)
  refine ⟨d,hd,hs',hord,hdL.trans heL,?_⟩
  have h1 := terminal_card_ge_23 hs'
  have h2 := terminal_card_le_splits hd
  omega

end ClassicalSchur.TerminalSaturation546
