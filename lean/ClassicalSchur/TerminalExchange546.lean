/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalThreeFree546
import ClassicalSchur.TerminalInequality546

/-!
# Counting the reasons at high sites after exchanges

Let `S` be an inclusion-maximal sum-free subset of `[1, 546]` containing 546, and let `J`
contain every site that some exchange can remove from `S`. A high site outside `S` with only one
reason in `S` has that reason in `J`, or it is a difference with a member outside `J`,
and each such member serves at most one site. This gives a twofold count on every
interval above 273.

Source: `research/obstruction-closure-matrix/small-certificate/exchange/README.md`.
-/

namespace ClassicalSchur.TerminalExchange546
open Finset TerminalInsert546 TerminalInequality546
open TerminalTokens546 (ltPairs)

/-- `Y` can replace `x`: one larger site, or two sites. -/
def Witness (S : Finset ℕ) (x : ℕ) (Y : Finset ℕ) : Prop :=
  Y ⊆ Icc 1 546 ∧ Disjoint Y S ∧ SF (S.erase x ∪ Y) ∧ ((∃ y, x < y ∧ Y = {y}) ∨ Y.card = 2)

def Loose (S : Finset ℕ) (x : ℕ) : Prop := ∃ Y, Witness S x Y

/-- Total weight of members, complements, halves, doubles, differences and sums. -/
def tokens (w : ℕ → ℕ) (M : Finset ℕ) : ℕ :=
  ∑ x ∈ M, single w x + ∑ p ∈ ltPairs M, (w (p.2 - p.1) + w (p.1 + p.2))

def point (z t : ℕ) : ℕ := if t = z then 1 else 0

theorem tokens_sum (I M : Finset ℕ) (w : ℕ → ℕ → ℕ) :
    tokens (fun t => ∑ z ∈ I, w z t) M = ∑ z ∈ I, tokens (w z) M := by
  simp only [tokens, single, sum_add_distrib]
  rw [sum_comm (s := I) (t := M), sum_comm (s := I) (t := M), sum_comm (s := I) (t := M),
    sum_comm (s := I) (t := M), sum_comm (s := I) (t := ltPairs M),
    sum_comm (s := I) (t := ltPairs M)]
  have h (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
      ∑ x ∈ M, (if p x then ∑ z ∈ I, w z (f x) else 0) =
        ∑ x ∈ M, ∑ z ∈ I, if p x then w z (f x) else 0 :=
    sum_congr rfl fun x _ => by split <;> simp
  rw [h, h]

/-- Pairs `a ≤ b` in `M ∪ {546}` that block `z`. -/
def Tok (M : Finset ℕ) (z : ℕ) : Finset (ℕ × ℕ) :=
  (insert 546 M ×ˢ insert 546 M).filter fun p => p.1 ≤ p.2 ∧ (p.1 + p.2 = z ∨ p.1 + z = p.2)

theorem mem_tok {M : Finset ℕ} {z : ℕ} {p : ℕ × ℕ} : p ∈ Tok M z ↔
    (p.1 ∈ insert 546 M ∧ p.2 ∈ insert 546 M) ∧ p.1 ≤ p.2 ∧
      (p.1 + p.2 = z ∨ p.1 + z = p.2) := by
  rw [Tok, mem_filter, mem_product]

theorem tok_le {M : Finset ℕ} (hM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 545) {z : ℕ} (h1 : 1 ≤ z)
    (h2 : z ≤ 545) :
    (if z ∈ M then 1 else 0) + (Tok M z).card + (if 2 * z ∈ M then 1 else 0) ≤
      tokens (point z) M := by
  classical
  have sub : Tok M z ⊆ ((M.filter fun x => 546 - x = z).image fun x => (x, 546)) ∪
      (((M.filter fun x => x < 273 ∧ 2 * x = z).image fun x => (x, x)) ∪
      (((ltPairs M).filter fun p => p.2 - p.1 = z) ∪
        ((ltPairs M).filter fun p => p.1 + p.2 = z))) := by
    rintro ⟨a, b⟩ h
    obtain ⟨⟨ha, hb⟩, hab, h⟩ := mem_tok.mp h
    simp only [mem_insert] at ha hb hab h
    simp only [mem_union, mem_image, mem_filter, ltPairs, mem_product, Prod.mk.injEq]
    have ha : a ∈ M := ha.resolve_left (by
      rintro rfl
      rcases hb with rfl | hb
      · omega
      · have := hM b hb
        omega)
    have a1 := hM a ha
    rcases hb with rfl | hb
    · exact Or.inl ⟨a, ⟨ha, by omega⟩, rfl, rfl⟩
    rcases h with h | h
    · rcases hab.lt_or_eq with k | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨⟨⟨ha, hb⟩, k⟩, h⟩))
      · exact Or.inr (Or.inl ⟨a, ⟨ha, by omega, by omega⟩, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨⟨ha, hb⟩, by omega⟩, by omega⟩))
  have c0 := card_le_card sub
  have c1 := card_union_le ((M.filter fun x => 546 - x = z).image fun x => (x, 546))
      (((M.filter fun x => x < 273 ∧ 2 * x = z).image fun x => (x, x)) ∪
      (((ltPairs M).filter fun p => p.2 - p.1 = z) ∪
        ((ltPairs M).filter fun p => p.1 + p.2 = z)))
  have c2 := card_union_le ((M.filter fun x => x < 273 ∧ 2 * x = z).image fun x => (x, x))
      (((ltPairs M).filter fun p => p.2 - p.1 = z) ∪
        ((ltPairs M).filter fun p => p.1 + p.2 = z))
  have c3 := card_union_le ((ltPairs M).filter fun p => p.2 - p.1 = z)
        ((ltPairs M).filter fun p => p.1 + p.2 = z)
  have i1 := card_image_le (s := M.filter fun x => 546 - x = z) (f := fun x => (x, 546))
  have i2 := card_image_le (s := M.filter fun x => x < 273 ∧ 2 * x = z) (f := fun x => (x, x))
  have e1 : (M.filter fun x => 546 - x = z).card = ∑ x ∈ M, point z (546 - x) := by
    rw [card_eq_sum_ones, sum_filter]; rfl
  have e2 : (M.filter fun x => x < 273 ∧ 2 * x = z).card =
      ∑ x ∈ M, if x < 273 then point z (2 * x) else 0 := by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold point
    split_ifs <;> simp_all
  have e3 : ((ltPairs M).filter fun p => p.2 - p.1 = z).card =
      ∑ p ∈ ltPairs M, point z (p.2 - p.1) := by
    rw [card_eq_sum_ones, sum_filter]; rfl
  have e4 : ((ltPairs M).filter fun p => p.1 + p.2 = z).card =
      ∑ p ∈ ltPairs M, point z (p.1 + p.2) := by
    rw [card_eq_sum_ones, sum_filter]; rfl
  have e5 : (if z ∈ M then 1 else 0) ≤ ∑ x ∈ M, point z x := by
    split
    · next h =>
      exact le_trans (by simp [point]) (single_le_sum (f := point z) (fun _ _ => Nat.zero_le _) h)
    · exact Nat.zero_le _
  have e6 : (if 2 * z ∈ M then 1 else 0) ≤
      ∑ x ∈ M, if x % 2 = 0 then point z (x / 2) else 0 := by
    split
    · next h =>
      exact le_trans (by simp [point]) (single_le_sum
        (f := fun x => if x % 2 = 0 then point z (x / 2) else 0) (fun _ _ => Nat.zero_le _) h)
    · exact Nat.zero_le _
  simp only [tokens, single, sum_add_distrib]
  omega

/-- The set, its members below 546 and a set of marked members holding all loose ones. -/
structure Marked (S J : Finset ℕ) : Prop where
  mem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 546
  top : 546 ∈ S
  sf : SF S
  max : ∀ z, 1 ≤ z → z ≤ 546 → z ∉ S → ¬ SF (insert z S)
  sub : J ⊆ S.erase 546
  loose : ∀ x ∈ S.erase 546, Loose S x → x ∈ J

variable {S J : Finset ℕ}

theorem Marked.low (h : Marked S J) {x : ℕ} (hx : x ∈ S.erase 546) : 1 ≤ x ∧ x ≤ 545 := by
  obtain ⟨hne, hx⟩ := mem_erase.mp hx
  have := h.mem x hx
  omega

private theorem obstruction {B : Finset ℕ} {z : ℕ} (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ 546) (hs : SF B)
    (hz : 274 ≤ z) (h : ¬ SF (insert z B)) :
    ∃ a ∈ B, ∃ b ∈ B, a ≤ b ∧ (a + b = z ∨ a + z = b) := by
  rcases insertion_obstruction (fun x hx => (hB x hx).1) hs (by omega) h
    with ⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩ | e
  · rcases le_total a b with k | k
    · exact ⟨a, ha, b, hb, k, Or.inl e⟩
    · exact ⟨b, hb, a, ha, k, Or.inl (by omega)⟩
  · exact ⟨a, ha, b, hb, by omega, Or.inr e⟩
  · have := hB _ e
    omega

/-- Removing a site of the only reason lets `z` in. -/
private theorem enter (h : Marked S J) {z : ℕ} (hz : 274 ≤ z)
    (hc : (Tok (S.erase 546) z).card ≤ 1) {p : ℕ × ℕ} (hp : p ∈ Tok (S.erase 546) z) {u : ℕ}
    (hu : u = p.1 ∨ u = p.2) : SF (insert z (S.erase u)) := by
  have hsub := erase_subset u S
  by_contra hn
  obtain ⟨a, ha, b, hb, hab, e⟩ := obstruction (fun x hx => h.mem x (hsub hx))
    (fun x hx y hy k => h.sf x (hsub hx) y (hsub hy) (hsub k)) hz hn
  have hq : (a, b) ∈ Tok (S.erase 546) z := by
    rw [mem_tok, insert_erase h.top]
    exact ⟨⟨hsub ha, hsub hb⟩, hab, e⟩
  have := card_le_one.mp hc _ hq _ hp
  subst this
  rcases hu with rfl | rfl
  · exact (mem_erase.mp ha).1 rfl
  · exact (mem_erase.mp hb).1 rfl

private theorem loose_one {x z : ℕ} (hz : z ≤ 546) (hxz : x < z) (hn : z ∉ S)
    (hs : SF (insert z (S.erase x))) : Loose S x := by
  refine ⟨{z}, ?_, disjoint_singleton_left.mpr hn, ?_, Or.inl ⟨z, hxz, rfl⟩⟩
  · rw [singleton_subset_iff, mem_Icc]
    omega
  · rwa [union_comm, ← insert_eq]

/-- `z` is a difference `y - a` and can replace `y`. -/
private def Via (S : Finset ℕ) (y z : ℕ) : Prop :=
  z ∉ S ∧ z < y ∧ y - z ∈ S ∧ SF (insert z (S.erase y))

private theorem via_unique (h : Marked S J) {y z z' : ℕ} (hy : y ∈ S.erase 546) (hyJ : y ∉ J)
    (hz : 274 ≤ z) (hlt : z < z') (v : Via S y z) (v' : Via S y z') : False := by
  classical
  obtain ⟨n, l, d, s⟩ := v
  obtain ⟨n', l', d', s'⟩ := v'
  have hy' := h.low hy
  have hsub := erase_subset y S
  have f {t : ℕ} (h1 : 274 ≤ t) (h2 : t ≤ 546) (hn : t ∉ S) (hs : SF (insert t (S.erase y))) :
      t ∈ free (S.erase y) :=
    mem_free.mpr ⟨mem_Icc.mpr ⟨by omega, h2⟩, fun k => hn (hsub k), hs⟩
  refine hyJ (h.loose y hy ⟨{z, z'}, ?_, ?_, ?_, Or.inr (card_pair hlt.ne)⟩)
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rw [mem_Icc]
    omega
  · rw [disjoint_left]
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact n
    · exact n'
  · have e : S.erase y ∪ {z, z'} = insert z (insert z' (S.erase y)) := by
      ext t
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    rw [e]
    by_contra hn
    rcases TerminalThree546.pair_conflict (f hz (by omega) n s) (f (by omega) (by omega) n' s') hlt hn
      with k | k | k
    · omega
    · refine h.sf _ d' _ (hsub k) ?_
      rwa [show y - z' + (z' - z) = y - z by omega]
    · have := h.mem _ (hsub k)
      omega

/-- Some unmarked high member serves `z`. -/
private def Served (S J : Finset ℕ) (z : ℕ) : Prop :=
  ∃ y ∈ (S.erase 546 \ J).filter (273 < ·), Via S y z

/-- Two tokens at each high site, up to the two kinds of exception. -/
private theorem twice (h : Marked S J) {z : ℕ} (hz : 274 ≤ z) (hz' : z ≤ 545)
    [DecidablePred (Served S J)] :
    2 ≤ tokens (point z) (S.erase 546) + tokens (point z) J +
      (if z ∈ S.erase 546 \ J then 1 else 0) +
      if Served S J z then 1 else 0 := by
  have tA := tok_le (M := S.erase 546) (fun x hx => h.low hx) (z := z) (by omega) hz'
  have tJ := tok_le (M := J) (fun x hx => h.low (h.sub hx)) (z := z) (by omega) hz'
  by_cases hA : z ∈ S.erase 546
  · rw [ite_eq_left hA] at tA
    by_cases hJ : z ∈ J
    · rw [ite_eq_left hJ] at tJ
      omega
    · rw [ite_eq_left (mem_sdiff.mpr ⟨hA, hJ⟩)]
      omega
  have hn : z ∉ S := fun k => hA (mem_erase.mpr ⟨by omega, k⟩)
  obtain ⟨a, ha, b, hb, hab, e⟩ := obstruction h.mem h.sf hz (h.max z (by omega) (by omega) hn)
  have hp : (a, b) ∈ Tok (S.erase 546) z := by
    rw [mem_tok, insert_erase h.top]
    exact ⟨⟨ha, hb⟩, hab, e⟩
  have hpos := card_pos.mpr ⟨_, hp⟩
  by_cases hc : (Tok (S.erase 546) z).card ≤ 1
  swap
  · omega
  have b1 := h.mem b hb
  have a1 := h.mem a ha
  have low {x : ℕ} (hx : x ∈ S) (hxz : x < z) (hu : x = a ∨ x = b) : x ∈ J :=
    h.loose x (mem_erase.mpr ⟨by omega, hx⟩)
      (loose_one (by omega) hxz hn (enter h hz hc hp hu))
  have aJ := low ha (by omega) (Or.inl rfl)
  have done (hbJ : b ∈ insert 546 J) : 1 ≤ (Tok J z).card :=
    card_pos.mpr ⟨(a, b), mem_tok.mpr ⟨⟨mem_insert_of_mem aJ, hbJ⟩, hab, e⟩⟩
  by_cases hbJ : b ∈ insert 546 J
  · have := done hbJ
    omega
  · have hzb : z < b := by
      rcases e with e | e
      · exact (hbJ (mem_insert_of_mem (low hb (by omega) (Or.inr rfl)))).elim
      · omega
    rw [mem_insert, not_or] at hbJ
    have : Served S J z := by
      refine ⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbJ.1, hb⟩, hbJ.2⟩, by omega⟩,
        hn, hzb, ?_, enter h hz hc hp (Or.inr rfl)⟩
      rwa [show b - z = a by omega]
    rw [ite_eq_left this]
    omega

private theorem interval_eq (l r t : ℕ) :
    (if l ≤ t ∧ t ≤ r then 1 else 0) = ∑ z ∈ Icc l r, point z t := by
  simp only [point, sum_ite_eq, mem_Icc]

/-- The twofold count on an interval above 273. -/
theorem exchange (h : Marked S J) {l r : ℕ} (hl : 274 ≤ l) (hr : r ≤ 545) :
    2 * (r + 1 - l) ≤ tokens (fun t => if l ≤ t ∧ t ≤ r then 1 else 0) (S.erase 546) +
      tokens (fun t => if l ≤ t ∧ t ≤ r then 1 else 0) J +
      2 * ((S.erase 546 \ J).filter (273 < ·)).card := by
  classical
  simp only [interval_eq, tokens_sum]
  have s := sum_le_sum fun z (hz : z ∈ Icc l r) =>
    twice h (hl.trans (mem_Icc.mp hz).1) ((mem_Icc.mp hz).2.trans hr)
  simp only [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul] at s
  have e1 : ∑ z ∈ Icc l r, (if z ∈ S.erase 546 \ J then 1 else 0) ≤
      ((S.erase 546 \ J).filter (273 < ·)).card := by
    rw [← sum_filter, ← card_eq_sum_ones]
    refine card_le_card fun z hz => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp hz
    have := mem_Icc.mp h1
    exact mem_filter.mpr ⟨h2, by omega⟩
  have e2 : ∑ z ∈ Icc l r, (if Served S J z then 1 else 0) ≤
      ((S.erase 546 \ J).filter (273 < ·)).card := by
    rw [← sum_filter, ← card_eq_sum_ones]
    have ex : ∀ z ∈ (Icc l r).filter (Served S J),
        ∃ y ∈ (S.erase 546 \ J).filter (273 < ·), Via S y z := fun z hz => (mem_filter.mp hz).2
    choose! f hf hv using ex
    refine card_le_card_of_injOn f hf fun z hz z' hz' e => ?_
    have m := mem_sdiff.mp (mem_filter.mp (hf z hz)).1
    have v := hv z hz
    have v' := hv z' hz'
    rw [← e] at v'
    have i := mem_Icc.mp (mem_filter.mp hz).1
    have i' := mem_Icc.mp (mem_filter.mp hz').1
    rcases lt_trichotomy z z' with k | k | k
    · exact (via_unique h m.1 m.2 (by omega) k v v').elim
    · exact k
    · exact (via_unique h m.1 m.2 (by omega) k v' v).elim
  omega

/-- Every site below 546 other than 273 has a token. -/
theorem ordinary (h : Marked S J) {l r : ℕ} (hl : 1 ≤ l) (hr : r ≤ 545) :
    target (fun t => if l ≤ t ∧ t ≤ r then 1 else 0) ≤
      tokens (fun t => if l ≤ t ∧ t ≤ r then 1 else 0) (S.erase 546) := by
  have one : ∀ z ∈ (Icc l r).erase 273, 1 ≤ tokens (point z) (S.erase 546) := by
    intro z hz
    obtain ⟨hne, hz⟩ := mem_erase.mp hz
    have hz := mem_Icc.mp hz
    have t := tok_le (M := S.erase 546) (fun x hx => h.low hx) (z := z) (by omega) (by omega)
    by_cases hS : z ∈ S
    · rw [ite_eq_left (mem_erase.mpr ⟨by omega, hS⟩)] at t
      omega
    have tok {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (e : a + b = z ∨ a + z = b) :
        1 ≤ (Tok (S.erase 546) z).card := by
      refine card_pos.mpr ⟨(a, b), ?_⟩
      rw [mem_tok, insert_erase h.top]
      exact ⟨⟨ha, hb⟩, hab, e⟩
    rcases insertion_obstruction (fun x hx => (h.mem x hx).1) h.sf
      (by omega) (h.max z (by omega) (by omega) hS)
      with ⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩ | e
    · rcases le_total a b with k | k
      · have := tok ha hb k (Or.inl e)
        omega
      · have := tok hb ha k (Or.inl (by omega))
        omega
    · have := tok ha hb (by omega) (Or.inr e)
      omega
    · rw [ite_eq_left (mem_erase.mpr ⟨by omega, e⟩)] at t
      omega
  have e : target (fun t => if l ≤ t ∧ t ≤ r then 1 else 0) = ((Icc l r).erase 273).card := by
    unfold target
    rw [← sum_filter, ← card_eq_sum_ones]
    congr 1
    ext z
    simp only [mem_filter, mem_erase, mem_Icc]
    omega
  rw [e, card_eq_sum_ones]
  simp only [interval_eq, tokens_sum]
  exact (sum_le_sum one).trans (sum_le_sum_of_subset (erase_subset _ _))

end ClassicalSchur.TerminalExchange546
