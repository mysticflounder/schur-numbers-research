/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalExchangeCheck546
import ClassicalSchur.TerminalExchange546
import ClassicalSchur.TerminalSound546

/-!
# Soundness of the checker for sets with few loose sites
-/

namespace ClassicalSchur.TerminalExchangeSound546
open Finset TerminalTables546 TerminalInequality546 TerminalSound546
open TerminalChecker546 hiding State step run shard
open TerminalExchangeCheck546 TerminalExchange546
open TerminalTokens546 (ltPairs)

/-! ### Sums over a described set -/

private theorem sum_split (A : Finset ℕ) (h : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ A, f x = ∑ x ∈ A.filter (fun x => x ≤ h), f x +
      ∑ x ∈ A.filter (fun x => h < x), f x := by
  rw [← sum_filter_add_sum_filter_not A (fun x => x ≤ h)]
  simp only [not_le]

private theorem lt_split (A : Finset ℕ) (h : ℕ) (g : ℕ × ℕ → ℕ) :
    ∑ p ∈ ltPairs A, g p = ∑ p ∈ ltPairs (A.filter fun x => x ≤ h), g p +
      ∑ x ∈ A.filter (fun x => x ≤ h), ∑ y ∈ A.filter (fun x => h < x), g (x, y) +
      ∑ p ∈ ltPairs (A.filter fun x => h < x), g p := by
  rw [← sum_product', ← sum_union, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext ⟨a, b⟩
    simp only [ltPairs, mem_filter, mem_product, mem_union]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      by_cases h1 : a ≤ h <;> by_cases h2 : b ≤ h
      · exact Or.inl (Or.inl ⟨⟨⟨ha, h1⟩, hb, h2⟩, hab⟩)
      · exact Or.inl (Or.inr ⟨⟨ha, h1⟩, hb, by omega⟩)
      · omega
      · exact Or.inr ⟨⟨⟨ha, by omega⟩, hb, by omega⟩, hab⟩
    · rintro ((⟨⟨⟨ha, _⟩, hb, _⟩, hab⟩ | ⟨⟨ha, _⟩, hb, _⟩) | ⟨⟨⟨ha, _⟩, hb, _⟩, hab⟩)
      · exact ⟨⟨ha, hb⟩, hab⟩
      · exact ⟨⟨ha, hb⟩, by omega⟩
      · exact ⟨⟨ha, hb⟩, hab⟩
  · rw [disjoint_left]
    rintro ⟨a, b⟩ hp hq
    simp only [ltPairs, mem_filter, mem_product, mem_union] at hp hq
    omega
  · rw [disjoint_left]
    rintro ⟨a, b⟩ hp hq
    simp only [ltPairs, mem_filter, mem_product] at hp hq
    omega

private theorem tri_eq (S : Finset ℕ) : (ltPairs S).card = tri S.card := by
  have h := TerminalTokens546.ltPairs_card S
  change _ = S.card * (S.card - 1) / 2
  rcases Nat.eq_zero_or_pos S.card with k | k
  · rw [k] at h ⊢
    omega
  · obtain ⟨u, hu⟩ : ∃ u, S.card = u + 1 := ⟨S.card - 1, by omega⟩
    rw [hu] at h ⊢
    rw [Nat.add_sub_cancel]
    have : (u + 1) * u = 2 * (ltPairs S).card := by nlinarith
    omega

/-- Membership facts for the first cell. -/
private theorem head_mem {A : Finset ℕ} {c : ℕ} {t : List ℕ} (h : Part A (c :: t)) :
    ∀ x ∈ A.filter (fun x => x ≤ hi (cid c)), lo (cid c) ≤ x ∧ x ≤ hi (cid c) :=
  fun x hx => ⟨h.2.2.2.1 x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

/-- A sum over a described set, bounded cell by cell. -/
private theorem row_le {f : ℕ → ℕ} {F : ℕ → ℕ} (L : List ℕ) :
    ∀ A : Finset ℕ, Part A L →
      (∀ i, ∀ x ∈ A, 2 ≤ i → i < 64 → lo i ≤ x → x ≤ hi i → f x ≤ F i) →
      ∑ x ∈ A, f x ≤ List.rec (motive := fun _ => ℕ) 0
        (fun d _ ih => Nat.add (Nat.mul (F (cid d)) (cnt d)) ih) L := by
  induction L with
  | nil => intro A h _; rw [show A = ∅ from h]; simp
  | cons c t ih =>
    intro A h hF
    rw [sum_split A (hi (cid c))]
    refine Nat.add_le_add ?_ (ih _ h.2.2.2.2.2 fun i x hx => hF i x (mem_filter.mp hx).1)
    have := sum_le_card_nsmul _ f (F (cid c)) fun x hx =>
      hF _ x (mem_filter.mp hx).1 h.1 h.2.1 (head_mem h x hx).1 (head_mem h x hx).2
    rwa [h.2.2.2.2.1, smul_eq_mul, mul_comm] at this

/-! ### The interval tests -/

private def ind (l r z : ℕ) : ℕ := if l ≤ z ∧ z ≤ r then 1 else 0

private theorem ind_le {l r a b z : ℕ} (h : a ≤ z) (h' : z ≤ b) : ind l r z ≤ hit l r a b := by
  unfold ind hit
  split
  · next k =>
    rw [Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)]
    exact le_rfl
  · exact Nat.zero_le _

private theorem joint_ge {l r a b a' b' x y : ℕ} (hx : a ≤ x ∧ x ≤ b) (hy : a' ≤ y ∧ y ≤ b')
    (hxy : x < y) : ind l r (y - x) + ind l r (x + y) ≤ joint l r a b a' b' := by
  have h : ind l r (y - x) + ind l r (x + y) ≤ pairHit l r a b a' b' :=
    Nat.add_le_add (ind_le (by simp only [Nat.sub_eq]; omega) (by simp only [Nat.sub_eq]; omega))
      (ind_le (by simp only [Nat.add_eq]; omega) (by simp only [Nat.add_eq]; omega))
  unfold joint
  rw [force_eq]
  cases hk : Nat.beq (pairHit l r a b a' b') 2
  · exact h
  · have hk := Nat.eq_of_beq_eq_true hk
    rw [hk] at h
    cases hc : Nat.ble (Nat.max a' (Nat.add l a)) (Nat.min b' (Nat.sub r a))
    · change _ ≤ 1
      by_contra hn
      have h1 : (l ≤ y - x ∧ y - x ≤ r) ∧ l ≤ x + y ∧ x + y ≤ r := by
        unfold ind at hn
        split_ifs at hn <;> omega
      have : Nat.max a' (Nat.add l a) ≤ Nat.min b' (Nat.sub r a) := by
        change max a' (l + a) ≤ min b' (r - a)
        omega
      rw [Nat.ble_eq_true_of_le this] at hc
      exact Bool.noConfusion hc
    · exact h

theorem countSum_ge (l r : ℕ) (L : List ℕ) : ∀ A : Finset ℕ, Part A L →
    ∑ x ∈ A, single (ind l r) x +
      ∑ p ∈ ltPairs A, (ind l r (p.2 - p.1) + ind l r (p.1 + p.2)) ≤ countSum l r L := by
  induction L with
  | nil => intro A h; rw [show A = ∅ from h]; simp [ltPairs]
  | cons c t ih =>
    intro A h
    have ih := ih _ h.2.2.2.2.2
    change _ ≤ force (lo (cid c)) fun a => force (hi (cid c)) fun b => force (cnt c) fun m =>
      m * singleHit l r a b + tri m * joint l r a b a b + m * countRow l r a b t +
        countSum l r t
    simp only [force_eq]
    rw [sum_split A (hi (cid c)), lt_split A (hi (cid c))]
    have h1 := sum_le_card_nsmul (A.filter fun x => x ≤ hi (cid c)) (fun x => single (ind l r) x)
      (singleHit l r (lo (cid c)) (hi (cid c))) (by
        intro x hx
        have hx := head_mem h x hx
        have a1 := ind_le (l := l) (r := r) hx.1 hx.2
        have a2 := ind_le (l := l) (r := r) (a := 546 - hi (cid c)) (b := 546 - lo (cid c))
          (z := 546 - x) (by omega) (by omega)
        have a3 := ind_le (l := l) (r := r) (a := 2 * lo (cid c)) (b := 2 * hi (cid c))
          (z := 2 * x) (by omega) (by omega)
        have a4 : (if x % 2 = 0 then ind l r (x / 2) else 0) ≤
            hit l r ((lo (cid c) + 1) / 2) (hi (cid c) / 2) := by
          split
          · exact ind_le (by omega) (by omega)
          · exact Nat.zero_le _
        change _ ≤ hit l r (lo (cid c)) (hi (cid c)) +
          hit l r (546 - hi (cid c)) (546 - lo (cid c)) +
          (hit l r (2 * lo (cid c)) (2 * hi (cid c)) +
            hit l r ((lo (cid c) + 1) / 2) (hi (cid c) / 2))
        unfold single
        split_ifs at a4 ⊢ <;> omega)
    have h2 := sum_le_card_nsmul (ltPairs (A.filter fun x => x ≤ hi (cid c)))
      (fun p => ind l r (p.2 - p.1) + ind l r (p.1 + p.2))
      (joint l r (lo (cid c)) (hi (cid c)) (lo (cid c)) (hi (cid c))) (by
        intro p hp
        have hlt := (mem_filter.mp hp).2
        have hp := mem_product.mp (mem_filter.mp hp).1
        exact joint_ge (head_mem h _ hp.1) (head_mem h _ hp.2) hlt)
    have h3 := sum_le_card_nsmul (A.filter fun x => x ≤ hi (cid c))
      (fun x => ∑ y ∈ A.filter (fun x => hi (cid c) < x),
        (ind l r (y - x) + ind l r (x + y)))
      (countRow l r (lo (cid c)) (hi (cid c)) t) (by
        intro x hx
        have a := head_mem h x hx
        exact row_le (f := fun y => ind l r (y - x) + ind l r (x + y))
          (F := fun k => joint l r (lo (cid c)) (hi (cid c)) (lo k) (hi k)) t
          _ h.2.2.2.2.2 fun k y hy _ _ h3 h4 =>
            joint_ge a ⟨h3, h4⟩ (a.2.trans_lt (mem_filter.mp hy).2))
    rw [tri_eq, h.2.2.2.2.1, smul_eq_mul] at h2
    rw [h.2.2.2.2.1, smul_eq_mul] at h1 h3
    dsimp only at h1 h3 ⊢
    omega

private theorem target_ind {l r : ℕ} (hl : 1 ≤ l) (hr : r ≤ 545) :
    demand l r ≤ target (ind l r) := by
  have h1 : target (ind l r) = ((Icc l r).erase 273).card := by
    unfold target ind
    rw [← sum_filter, ← card_eq_sum_ones]
    congr 1
    ext z
    simp only [mem_filter, mem_erase, mem_Icc]
    omega
  rw [h1]
  change r + 1 - l - cond (Nat.ble l 273) (cond (Nat.ble 273 r) 1 0) 0 ≤ _
  by_cases h : 273 ∈ Icc l r
  · rw [card_erase_of_mem h, Nat.card_Icc]
    have := mem_Icc.mp h
    rw [Nat.ble_eq_true_of_le this.1, Nat.ble_eq_true_of_le this.2]
    exact le_rfl
  · rw [erase_eq_of_notMem h, Nat.card_Icc]
    exact Nat.sub_le _ _

/-- The state describes the set and its marked members. -/
def Desc (S J : Finset ℕ) (s : State) : Prop :=
  Part (S.erase 546) s.1 ∧ Part J s.2.1 ∧ ((S.erase 546 \ J).filter (273 < ·)).card = s.2.2

theorem once_sound {S J : Finset ℕ} (h : Marked S J) {L : List ℕ} (hL : Part (S.erase 546) L)
    (a b : ℕ) : onceKill a b L = false := by
  rw [Bool.eq_false_iff]
  intro hc
  simp only [onceKill, force_eq] at hc
  have hc := Nat.le_of_ble_eq_true hc
  have h1 := countSum_ge (left a) (right b) L _ hL
  have h2 := ordinary h (l := left a) (r := right b) (Nat.succ_pos _) (Nat.min_le_left _ _)
  have h3 := target_ind (l := left a) (r := right b) (Nat.succ_pos _) (Nat.min_le_left _ _)
  have h4 := (h3.trans h2).trans h1
  omega

theorem twice_sound {S J : Finset ℕ} (h : Marked S J) {s : State} (hs : Desc S J s) (a b : ℕ) :
    twiceKill a b s.1 s.2.1 s.2.2 = false := by
  rw [Bool.eq_false_iff]
  intro hc
  simp only [twiceKill, force_eq, Bool.and_eq_true] at hc
  obtain ⟨hl, hc⟩ := hc
  have hl := Nat.le_of_ble_eq_true hl
  have hc := Nat.le_of_ble_eq_true hc
  have h1 := countSum_ge (left a) (right b) _ _ hs.1
  have h2 := countSum_ge (left a) (right b) _ _ hs.2.1
  have h3 := exchange h (l := left a) (r := right b) hl (Nat.min_le_left _ _)
  rw [hs.2.2] at h3
  have h4 := h3.trans (Nat.add_le_add_right (Nat.add_le_add h1 h2) _)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one] at hc
  omega

/-! ### The run -/

def Alive (S J : Finset ℕ) (st : List State) : Prop := ∃ s ∈ st, Desc S J s

private theorem alive_cons {S J : Finset ℕ} {s : State} {st : List State} :
    Alive S J (s :: st) ↔ Desc S J s ∨ Alive S J st := by
  simp [Alive]

private theorem kids_rest {S J : Finset ℕ} {g : ℕ} {L : List ℕ} {bad rest : List State}
    {put : List ℕ → State} (hb : Alive S J bad) (hr : Alive S J rest) :
    Alive S J (kids g L bad put rest) := by
  unfold kids
  cases L.drop g with
  | nil => exact hb
  | cons c suf =>
    simp only [force_eq]
    cases Nat.ble (cid c) 31
    · exact hb
    · obtain ⟨s, hs, h⟩ := hr
      exact ⟨s, List.mem_append_right _ hs, h⟩

private theorem kids_split {S J A : Finset ℕ} {g : ℕ} {L : List ℕ} {bad rest : List State}
    {put : List ℕ → State} (hb : Alive S J bad) (hL : Part A L)
    (hp : ∀ K, Part A K → Desc S J (put K)) : Alive S J (kids g L bad put rest) := by
  unfold kids
  cases hd : L.drop g with
  | nil => exact hb
  | cons c suf =>
    simp only [force_eq]
    cases hi : Nat.ble (cid c) 31
    · exact hb
    · rw [← List.take_append_drop g L, hd] at hL
      obtain ⟨k, k1, k2, k3⟩ := child_sound (Nat.le_of_ble_eq_true hi) _ _ hL
      refine ⟨put (child (L.take g) suf (cid c) (cnt c) k), ?_, hp _ k3⟩
      refine List.mem_append_left _ (List.mem_map.mpr
        ⟨k - (cnt c - half (cid c)), List.mem_range.mpr ?_, ?_⟩)
      · change _ < min (cnt c) (half (cid c)) + 1 - (cnt c - half (cid c))
        omega
      · change put (child _ _ _ _ (cnt c - half (cid c) + _)) = _
        rw [show cnt c - half (cid c) + (k - (cnt c - half (cid c))) = k by omega]

theorem step_sound {S J : Finset ℕ} (hS : Marked S J) {x : ℕ} {L M : List ℕ} {v : ℕ}
    {rest : List State} (h : Alive S J ((L, M, v) :: rest)) : Alive S J (step x L M v rest) := by
  have cnd {p : Bool} {s t : List State} (hs : p = true → Alive S J s) (ht : Alive S J t) :
      Alive S J (cond p s t) := by
    cases p
    · exact ht
    · exact hs rfl
  unfold step
  simp only [force_eq]
  rcases alive_cons.mp h with hs | hrest
  · refine cnd (fun _ => cnd (fun k => ?_) h) (cnd (fun _ => cnd (fun k => ?_) h)
      (cnd (fun _ => ?_) ?_))
    · exact absurd ((once_sound hS hs.1 _ _).symm.trans k) Bool.false_ne_true
    · exact absurd ((twice_sound hS hs _ _).symm.trans k) Bool.false_ne_true
    · exact kids_split h hs.1 fun K hK => ⟨hK, hs.2⟩
    · exact kids_split h hs.2.1 fun K hK => ⟨hs.1, hK, hs.2.2⟩
  · exact cnd (fun _ => cnd (fun _ => hrest) h) (cnd (fun _ => cnd (fun _ => hrest) h)
      (cnd (fun _ => kids_rest h hrest) (kids_rest h hrest)))

theorem run_sound {S J : Finset ℕ} (hS : Marked S J) (fuel : ℕ) :
    ∀ (t : ℕ) (st : List State), Alive S J st → Alive S J (run fuel t st) := by
  induction fuel with
  | zero => intro t st h; exact h
  | succ n ih =>
    intro t st h
    cases st with
    | nil => obtain ⟨s, hs, _⟩ := h; simp at hs
    | cons s rest =>
      change Alive S J (forceList s.1 fun L => forceList s.2.1 fun M => force s.2.2 fun v =>
        force (Nat.shiftRight t 24) fun t' => run n t' (step (Nat.mod t 16777216) L M v rest))
      simp only [forceList_eq, force_eq]
      exact ih _ _ (step_sound hS h)

private theorem eqList_spec : ∀ s t : List ℕ, eqList s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    have h : (Nat.beq a b && eqList s t) = true := h
    rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqList_spec s t h.2]
  | [], _ :: _, h => by simp [eqList] at h
  | _ :: _, [], h => by simp [eqList] at h

theorem eqStates_spec : ∀ s t : List State, eqStates s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    have h : ((eqList a.1 b.1 && (eqList a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2)) &&
      eqStates s t) = true := h
    simp only [Bool.and_eq_true] at h
    rw [eqStates_spec s t h.2, Prod.ext (eqList_spec _ _ h.1.1)
      (Prod.ext (eqList_spec _ _ h.1.2.1) (Nat.eq_of_beq_eq_true h.1.2.2))]
  | [], _ :: _, h => by simp [eqStates] at h
  | _ :: _, [], h => by simp [eqStates] at h

theorem shard_sound {S J : Finset ℕ} (hS : Marked S J) {fuel tokens : ℕ} {s t : List State}
    (h : shard fuel tokens s t = true) (hs : Alive S J s) : Alive S J t :=
  eqStates_spec _ _ h ▸ run_sound hS fuel tokens s hs

/-! ### The starting states -/

private theorem ends : lo 4 = 1 ∧ hi 4 = 136 ∧ lo 5 = 137 ∧ hi 5 = 272 ∧ lo 3 = 274 ∧
    hi 3 = 545 := by decide +kernel

private theorem part_three {M : Finset ℕ} (hM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273)
    (hc : M.card ≤ 31) : Part M (cell 4 (M.filter (· ≤ 136)).card ++
      (cell 5 (M.card - (M.filter (273 < ·)).card - (M.filter (· ≤ 136)).card) ++
        (cell 3 (M.filter (273 < ·)).card ++ []))) ∧
      (M.filter (· ≤ 136)).card ≤ M.card - (M.filter (273 < ·)).card := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ends
  have c1 := card_filter_add_card_filter_not (s := M) (fun x => x ≤ 136)
  have c2 := card_filter_add_card_filter_not (s := M.filter fun x => ¬ x ≤ 136) (fun x => x ≤ 272)
  have s2 : (M.filter fun x => ¬ x ≤ 136).filter (fun x => ¬ x ≤ 272) = M.filter (273 < ·) := by
    rw [filter_filter]
    refine filter_congr fun x hx => ?_
    have := hM x hx
    omega
  rw [s2] at c2
  have u1 : (M.filter fun x => 136 < x) = M.filter fun x => ¬ x ≤ 136 :=
    filter_congr fun x _ => by omega
  refine ⟨?_, by omega⟩
  refine part_cell (by norm_num) (by norm_num) (by omega) ?_ ?_ (by rw [e2]) ?_
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · rw [mem_cell (by omega) hd, e2, e3]
      norm_num
    · rw [List.append_nil] at hd
      rw [mem_cell (by omega) hd, e2, e5]
      norm_num
  · intro x hx
    rw [e1]
    exact (hM x hx).1
  · rw [e2, u1]
    refine part_cell (by norm_num) (by norm_num) (by omega) ?_ ?_ (by rw [e4]; omega) ?_
    · intro d hd
      rw [List.append_nil] at hd
      rw [mem_cell (by omega) hd, e4, e5]
      norm_num
    · intro x hx
      have := (mem_filter.mp hx).2
      omega
    · have u2 : (M.filter fun x => ¬ x ≤ 136).filter (fun x => 272 < x) = M.filter (273 < ·) := by
        rw [← s2]
        exact filter_congr fun x _ => by omega
      rw [e4, u2]
      refine part_cell (by norm_num) (by norm_num) (by omega) (by simp) ?_ ?_ ?_
      · intro x hx
        have := (mem_filter.mp hx).2
        omega
      · rw [e6, filter_true_of_mem fun x hx => (hM x (mem_filter.mp hx).1).2.1]
      · change filter _ _ = ∅
        rw [e6, filter_eq_empty_iff]
        intro x hx
        have := (hM x (mem_filter.mp hx).1).2.1
        omega

theorem roots_alive {S J : Finset ℕ} (h : Marked S J) {m n : ℕ} (hm : (S.erase 546).card = m)
    (hn : J.card = n) (hm' : m ≤ 31) : Alive S J (roots m n) := by
  have h273 : 273 ∉ S := fun k => h.sf 273 k 273 k h.top
  have hA : ∀ x ∈ S.erase 546, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273 := fun x hx =>
    ⟨(h.low hx).1, (h.low hx).2, fun e => h273 (e ▸ (mem_erase.mp hx).2)⟩
  have hnm := card_le_card h.sub
  obtain ⟨pA, sA⟩ := part_three hA (by omega)
  obtain ⟨pJ, sJ⟩ := part_three (fun x hx => hA x (h.sub hx)) (by omega)
  have i1 := card_le_card (filter_subset_filter (· ≤ 136) h.sub)
  have i2 := card_le_card (filter_subset_filter (273 < ·) h.sub)
  have i3 := card_filter_le (S.erase 546) (273 < ·)
  have i4 := card_filter_le J (273 < ·)
  have mid : J.card - (J.filter (273 < ·)).card - (J.filter (· ≤ 136)).card ≤
      (S.erase 546).card - ((S.erase 546).filter (273 < ·)).card -
        ((S.erase 546).filter (· ≤ 136)).card := by
    have key (M : Finset ℕ) (hM : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273) :
        M.card - (M.filter (273 < ·)).card - (M.filter (· ≤ 136)).card =
          (M.filter fun x => 136 < x ∧ x ≤ 272).card := by
      have c1 := card_filter_add_card_filter_not (s := M) (fun x => x ≤ 136)
      have c2 := card_filter_add_card_filter_not (s := M.filter fun x => ¬ x ≤ 136)
        (fun x => x ≤ 272)
      rw [filter_filter, filter_filter] at c2
      have s1 : (M.filter fun x => ¬ x ≤ 136 ∧ x ≤ 272) = M.filter fun x => 136 < x ∧ x ≤ 272 :=
        filter_congr fun x _ => by omega
      have s2 : (M.filter fun x => ¬ x ≤ 136 ∧ ¬ x ≤ 272) = M.filter (273 < ·) :=
        filter_congr fun x hx => by have := hM x hx; omega
      rw [s1, s2] at c2
      omega
    rw [key J fun x hx => hA x (h.sub hx), key _ hA]
    exact card_le_card (filter_subset_filter _ h.sub)
  have v : ((S.erase 546 \ J).filter (273 < ·)).card =
      ((S.erase 546).filter (273 < ·)).card - (J.filter (273 < ·)).card := by
    rw [← card_sdiff_of_subset (filter_subset_filter _ h.sub)]
    congr 1
    ext x
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [hm] at pA sA i3 mid
  rw [hn] at pJ sJ i4 mid
  have D := (⟨pA, pJ, v⟩ : Desc S J (_, _, _))
  refine ⟨_, ?_, D⟩
  simp only [roots, List.mem_flatMap, List.mem_range]
  refine ⟨_, Nat.lt_succ_of_le i3, _, Nat.lt_succ_of_le (Nat.le_min.mpr ⟨i2, i4⟩), _,
    Nat.lt_succ_of_le sA, _, Nat.lt_succ_of_le (Nat.le_min.mpr ⟨i1, sJ⟩), ?_⟩
  rw [Nat.ble_eq_true_of_le (show Nat.sub (Nat.sub n _) _ ≤ Nat.sub (Nat.sub m _) _ from mid)]
  simp only [Bool.cond_true, forceList_eq]
  have k := twice_sound h D 16 32
  simp only at k
  erw [k]
  exact List.mem_singleton_self _

end ClassicalSchur.TerminalExchangeSound546
