/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalTables546
import ClassicalSchur.TerminalRepeats546

/-!
# Soundness of the size-25 refinement-tree checker

If some state of the stack describes the set `A`, then so does some state of
the stack returned by `run`. A run that ends with the empty stack therefore
excludes every set described at the start.
-/

namespace ClassicalSchur.TerminalSound546
open Finset TerminalChecker546 TerminalTables546 TerminalInequality546 TerminalData546
open TerminalTokens546 (ltPairs)

@[simp] theorem forceList_eq {β : Type} (L : List ℕ) (k : List ℕ → β) :
    forceList L k = k L := by
  induction L generalizing k with
  | nil => rfl
  | cons a t ih =>
    change force a (fun a => forceList t fun t => k (a :: t)) = _
    rw [force_eq, ih]

/-- The list describes `A`: its cells are increasing and hold all of `A`. -/
def Part : Finset ℕ → List ℕ → Prop
  | A, [] => A = ∅
  | A, c :: t => 2 ≤ cid c ∧ cid c < 64 ∧ (∀ d ∈ t, hi (cid c) < lo (cid d)) ∧
      (∀ x ∈ A, lo (cid c) ≤ x) ∧ (A.filter fun x => x ≤ hi (cid c)).card = cnt c ∧
      Part (A.filter fun x => hi (cid c) < x) t

theorem part_valid {L : List ℕ} : ∀ {A : Finset ℕ}, Part A L →
    ∀ c ∈ L, 2 ≤ cid c ∧ cid c < 64 := by
  induction L with
  | nil => simp
  | cons c t ih =>
    intro A h d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨h.1, h.2.1⟩
    · exact ih h.2.2.2.2.2 d hd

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

theorem priceSum_ge {T P : ℕ} (hP : ∀ {i : ℕ} {S : Finset ℕ}, 2 ≤ i → i < 64 →
      S.card ≤ 24 → (∀ x ∈ S, lo i ≤ x ∧ x ≤ hi i) →
      ∑ x ∈ S, lane T 32 x ≤ lane P 32 (32 * i + S.card)) (L : List ℕ) :
    ∀ A : Finset ℕ, A.card ≤ 24 → Part A L → ∑ x ∈ A, lane T 32 x ≤ priceSum P L := by
  induction L with
  | nil => intro A _ h; rw [show A = ∅ from h]; simp
  | cons c t ih =>
    intro A hA h
    rw [sum_split A (hi (cid c))]
    have h1 := hP h.1 h.2.1 ((card_filter_le _ _).trans hA) (head_mem h)
    rw [h.2.2.2.2.1, show 32 * cid c + cnt c = c from Nat.div_add_mod c 32] at h1
    exact Nat.add_le_add h1 (ih _ ((card_filter_le _ _).trans hA) h.2.2.2.2.2)

/-- A sum over a described set, bounded cell by cell. -/
private theorem row_le {f : ℕ → ℕ} {F : ℕ → ℕ} (L : List ℕ)
    (hF : ∀ i x, 2 ≤ i → i < 64 → lo i ≤ x → x ≤ hi i → f x ≤ F i) :
    ∀ A : Finset ℕ, Part A L →
      ∑ x ∈ A, f x ≤ List.rec (motive := fun _ => ℕ) 0
        (fun d _ ih => Nat.add (Nat.mul (F (cid d)) (cnt d)) ih) L := by
  induction L with
  | nil => intro A h; rw [show A = ∅ from h]; simp
  | cons c t ih =>
    intro A h
    rw [sum_split A (hi (cid c))]
    refine Nat.add_le_add ?_ (ih _ h.2.2.2.2.2)
    have := sum_le_card_nsmul _ f (F (cid c)) fun x hx =>
      hF _ x h.1 h.2.1 (head_mem h x hx).1 (head_mem h x hx).2
    rwa [h.2.2.2.2.1, smul_eq_mul, mul_comm] at this

private theorem row_ge {f : ℕ → ℕ} {F : ℕ → ℕ} (L : List ℕ) :
    ∀ A : Finset ℕ, Part A L →
      (∀ i x, 2 ≤ i → i < 64 → lo i ≤ x → x ≤ hi i → F i ≤ f x) →
      List.rec (motive := fun _ => ℕ) 0
        (fun d _ ih => Nat.add (Nat.mul (F (cid d)) (cnt d)) ih) L ≤ ∑ x ∈ A, f x := by
  induction L with
  | nil => intro A h _; exact Nat.zero_le _
  | cons c t ih =>
    intro A h hF
    rw [sum_split A (hi (cid c))]
    refine Nat.add_le_add ?_ (ih _ h.2.2.2.2.2 hF)
    have := card_nsmul_le_sum _ f (F (cid c)) fun x hx =>
      hF _ x h.1 h.2.1 (head_mem h x hx).1 (head_mem h x hx).2
    rwa [h.2.2.2.2.1, smul_eq_mul, mul_comm] at this

/-- Scaled weight of a pair sum above 546. -/
private def above (p : ℕ × ℕ) : ℕ := if 546 < p.1 + p.2 then 8 * wt (p.1 + p.2) else 0

theorem spillSum_le (L : List ℕ) :
    ∀ A : Finset ℕ, Part A L → spillSum L ≤ ∑ p ∈ ltPairs A, above p := by
  induction L with
  | nil => intro A _; exact Nat.zero_le _
  | cons c t ih =>
    intro A h
    rw [lt_split A (hi (cid c))]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (ih _ h.2.2.2.2.2)
    · have := card_nsmul_le_sum (ltPairs (A.filter fun x => x ≤ hi (cid c))) above
        (lane spillTable 24 (65 * cid c)) (by
          intro p hp
          have hp := mem_product.mp (mem_filter.mp hp).1
          have := spill_ok h.1 h.2.1 h.1 h.2.1 (head_mem h _ hp.1) (head_mem h _ hp.2)
          rwa [show 64 * cid c + cid c = 65 * cid c by omega] at this)
      rwa [tri_eq, h.2.2.2.2.1, smul_eq_mul, mul_comm] at this
    · have := card_nsmul_le_sum (A.filter fun x => x ≤ hi (cid c))
        (fun x => ∑ y ∈ A.filter (fun x => hi (cid c) < x), above (x, y))
        (spillRow (cid c) t) (by
          intro x hx
          exact row_ge (f := fun y => above (x, y))
            (F := fun k => lane spillTable 24 (64 * cid c + k)) t _ h.2.2.2.2.2
            fun k y h1 h2 h3 h4 =>
              spill_ok h.1 h.2.1 h1 h2 (head_mem h x hx) ⟨h3, h4⟩)
      rwa [h.2.2.2.2.1, smul_eq_mul] at this

/-! ### The weight test -/

theorem price_sound {A : Finset ℕ} (hA : Good A) {L : List ℕ} {ch : ℕ} (h : Part A L)
    (hch : ch ≤ 8 * repeats A wt) :
    priceKill priceTable0 goal0 L ch = false ∧ priceKill priceTable1 goal1 L ch = false := by
  have hs := spillSum_le L A h
  have hs' : ∑ p ∈ ltPairs A, above p = 8 * ∑ p ∈ spillPairs A, wt (p.1 + p.2) := by
    simp only [above, spillPairs, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [hs'] at hs
  have tilt (T : ℕ) (j : ℤ) (hT : ∀ x, 1 ≤ x → x ≤ 545 →
      ((lane T 32 x : ℕ) : ℤ) = price wt 1000000 j 2 x + 16000000) :
      ((∑ x ∈ A, lane T 32 x : ℕ) : ℤ) = ∑ x ∈ A, price wt 1000000 j 2 x + 384000000 := by
    push_cast
    rw [sum_congr rfl fun x hx => hT x (hA.mem x hx).1 (hA.mem x hx).2.1,
      sum_add_distrib, sum_const, hA.card]
    norm_num
  have t0 := tilt tiltTable0 (-1) fun x h h' => (tilt_ok h h').1
  have t1 := tilt tiltTable1 0 fun x h h' => (tilt_ok h h').2
  have w0 := weighted hA wt 1000000 2 (-1) 2 (by norm_num) (by norm_num) pairBound
  have w1 := weighted hA wt 1000000 2 0 2 (by norm_num) (by norm_num) pairBound
  have p0 := priceSum_ge (fun a b c d => (price_ok a b c d).1) L A hA.card.le h
  have p1 := priceSum_ge (fun a b c d => (price_ok a b c d).2) L A hA.card.le h
  have g := goal_ok
  have key {P g : ℕ} (hk : g + spillSum L + ch ≤ priceSum P L) :
      priceKill P g L ch = false := by
    rw [Bool.eq_false_iff]
    intro hc
    have := Nat.le_of_ble_eq_true hc
    simp only [Nat.add_eq, Nat.succ_eq_add_one] at this
    omega
  constructor
  · apply key
    generalize ∑ p ∈ spillPairs A, wt (p.1 + p.2) = O at *
    omega
  · apply key
    generalize ∑ p ∈ spillPairs A, wt (p.1 + p.2) = O at *
    omega

/-! ### The interval test -/

private def ind (l r z : ℕ) : ℕ := if l ≤ z ∧ z ≤ r then 1 else 0

private theorem ind_le {l r a b z : ℕ} (h : a ≤ z) (h' : z ≤ b) : ind l r z ≤ hit l r a b := by
  unfold ind hit
  split
  · next k =>
    rw [Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)]
    exact le_rfl
  · exact Nat.zero_le _

theorem windowSum_ge (l r : ℕ) (L : List ℕ) : ∀ A : Finset ℕ, Part A L →
    ∑ x ∈ A, single (ind l r) x +
      ∑ p ∈ ltPairs A, (ind l r (p.2 - p.1) + ind l r (p.1 + p.2)) ≤ windowSum l r L := by
  induction L with
  | nil => intro A h; rw [show A = ∅ from h]; simp [ltPairs]
  | cons c t ih =>
    intro A h
    have ih := ih _ h.2.2.2.2.2
    change _ ≤ force (lo (cid c)) fun a => force (hi (cid c)) fun b => force (cnt c) fun m =>
      m * singleHit l r a b + tri m * pairHit l r a b a b + m * windowRow l r a b t +
        windowSum l r t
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
      (pairHit l r (lo (cid c)) (hi (cid c)) (lo (cid c)) (hi (cid c))) (by
        intro p hp
        have hp := mem_product.mp (mem_filter.mp hp).1
        have a := head_mem h _ hp.1
        have b := head_mem h _ hp.2
        exact Nat.add_le_add (ind_le (by simp only [Nat.sub_eq]; omega)
          (by simp only [Nat.sub_eq]; omega)) (ind_le (by simp only [Nat.add_eq]; omega)
          (by simp only [Nat.add_eq]; omega)))
    have h3 := sum_le_card_nsmul (A.filter fun x => x ≤ hi (cid c))
      (fun x => ∑ y ∈ A.filter (fun x => hi (cid c) < x),
        (ind l r (y - x) + ind l r (x + y)))
      (windowRow l r (lo (cid c)) (hi (cid c)) t) (by
        intro x hx
        have a := head_mem h x hx
        exact row_le (f := fun y => ind l r (y - x) + ind l r (x + y))
          (F := fun k => pairHit l r (lo (cid c)) (hi (cid c)) (lo k) (hi k)) t
          (fun k y _ _ h3 h4 => Nat.add_le_add
            (ind_le (by simp only [Nat.sub_eq]; omega) (by simp only [Nat.sub_eq]; omega))
            (ind_le (by simp only [Nat.add_eq]; omega) (by simp only [Nat.add_eq]; omega)))
          _ h.2.2.2.2.2)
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

theorem window_sound {A : Finset ℕ} (hA : Good A) {L : List ℕ} (h : Part A L) (a b : ℕ) :
    windowKill a b L = false := by
  rw [Bool.eq_false_iff]
  intro hc
  simp only [windowKill, force_eq] at hc
  have hc := Nat.le_of_ble_eq_true hc
  set l := Nat.succ (Nat.div (Nat.mul 546 a) 16)
  set r := Nat.min 545 (Nat.div (Nat.mul 546 b) 16)
  have h1 := windowSum_ge l r L A h
  have h2 := basic hA (ind l r)
  have h3 := target_ind (l := l) (r := r) (Nat.succ_pos _) (Nat.min_le_left _ _)
  omega

/-! ### Splitting a cell -/

private theorem cid_code {i m : ℕ} (hm : m < 32) : cid (32 * i + m) = i := by
  change (32 * i + m) / 32 = i
  omega

private theorem cnt_code {i m : ℕ} (hm : m < 32) : cnt (32 * i + m) = m := by
  change (32 * i + m) % 32 = m
  omega

theorem mem_cell {i m d : ℕ} (hm : m < 32) (h : d ∈ cell i m) : cid d = i := by
  unfold cell at h
  cases hb : Nat.beq m 0 <;> rw [hb] at h
  · rw [List.mem_singleton.mp h]
    exact cid_code hm
  · simp at h

theorem part_cell {A : Finset ℕ} {i m : ℕ} {t : List ℕ} (h : 2 ≤ i) (h' : i < 64)
    (hm : m < 32) (hlt : ∀ d ∈ t, hi i < lo (cid d)) (hlo : ∀ x ∈ A, lo i ≤ x)
    (hc : (A.filter fun x => x ≤ hi i).card = m)
    (ht : Part (A.filter fun x => hi i < x) t) : Part A (cell i m ++ t) := by
  unfold cell
  cases hb : Nat.beq m 0
  · change Part A ((32 * i + m) :: t)
    unfold Part
    rw [cid_code hm, cnt_code hm]
    exact ⟨h, h', hlt, hlo, hc, ht⟩
  · have h0 : m = 0 := Nat.eq_of_beq_eq_true hb
    rw [h0, card_eq_zero, filter_eq_empty_iff] at hc
    rw [filter_true_of_mem fun x hx => not_le.mp (hc hx)] at ht
    exact ht

private theorem card_interval {S : Finset ℕ} {a b : ℕ} (h : ∀ x ∈ S, a ≤ x ∧ x < b) :
    S.card ≤ b - a := by
  rw [← Nat.card_Ico]
  exact card_le_card fun x hx => mem_Ico.mpr (h x hx)

theorem child_sound {suf : List ℕ} {c : ℕ} (hc : cid c ≤ 31) (pre : List ℕ) :
    ∀ A : Finset ℕ, Part A (pre ++ c :: suf) → ∃ k,
      cnt c - half (cid c) ≤ k ∧ k ≤ min (cnt c) (half (cid c)) ∧
        Part A (child pre suf (cid c) (cnt c) k) := by
  have hm : cnt c < 32 := Nat.mod_lt _ (by norm_num)
  induction pre with
  | nil =>
    intro A h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨s1, s2, s3, s4, s5⟩ := split_ok h1 hc
    have v := cell_ok (i := 2 * cid c) (by omega) (by omega)
    have v' := cell_ok (i := 2 * cid c + 1) (by omega) (by omega)
    set i := cid c
    have hsum : (A.filter fun x => x ≤ hi (2 * i)).card +
        ((A.filter fun x => hi (2 * i) < x).filter fun x => x ≤ hi (2 * i + 1)).card =
          cnt c := by
      rw [← h5, ← card_filter_add_card_filter_not (s := A.filter fun x => x ≤ hi i)
        (fun x => x ≤ hi (2 * i)), filter_filter, filter_filter, filter_filter]
      congr 2 <;> refine filter_congr fun x _ => ?_ <;> omega
    have b1 : (A.filter fun x => x ≤ hi (2 * i)).card ≤ half i := by
      have := card_interval (S := A.filter fun x => x ≤ hi (2 * i)) (a := lo i)
        (b := hi (2 * i) + 1) fun x hx => by
          have := mem_filter.mp hx
          have := h4 x this.1
          omega
      omega
    have b2 : ((A.filter fun x => hi (2 * i) < x).filter
        fun x => x ≤ hi (2 * i + 1)).card ≤ half i := by
      have := card_interval (S := (A.filter fun x => hi (2 * i) < x).filter
        fun x => x ≤ hi (2 * i + 1)) (a := hi (2 * i) + 1) (b := hi i + 1) fun x hx => by
          simp only [mem_filter] at hx
          omega
      omega
    refine ⟨(A.filter fun x => x ≤ hi (2 * i)).card, by omega, by omega, ?_⟩
    refine part_cell (i := 2 * i) (by omega) (by omega) (by omega) ?_
      (fun x hx => s1 ▸ h4 x hx) rfl ?_
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · rw [mem_cell (by simp only [Nat.sub_eq]; omega) hd]
        change _ < lo (2 * i + 1)
        omega
      · have := h3 d hd
        omega
    · refine part_cell (i := 2 * i + 1) (by omega) (by omega)
        (by simp only [Nat.sub_eq]; omega) ?_ ?_ (by simp only [Nat.sub_eq]; omega) ?_
      · intro d hd
        have := h3 d hd
        omega
      · intro x hx
        have := (mem_filter.mp hx).2
        omega
      · rw [filter_filter, s3]
        convert h6 using 2
        omega
  | cons e t ih =>
    intro A h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨k, k1, k2, k3⟩ := ih _ h6
    refine ⟨k, k1, k2, h1, h2, ?_, h4, h5, k3⟩
    have vc := part_valid h6 c (by simp)
    obtain ⟨s1, s2, _, s4, _⟩ := split_ok vc.1 hc
    have v := cell_ok (i := 2 * cid c) (by omega) (by omega)
    have hlo := h3 c (by simp)
    intro d hd
    have hd : d ∈ child t suf (cid c) (cnt c) k := hd
    simp only [child, List.mem_append] at hd
    rcases hd with hd | hd | hd | hd
    · exact h3 d (by simp [hd])
    · rw [mem_cell (by omega) hd]
      change _ < lo (2 * cid c)
      omega
    · rw [mem_cell (by simp only [Nat.sub_eq]; omega) hd]
      change _ < lo (2 * cid c + 1)
      omega
    · exact h3 d (by simp [hd])

end ClassicalSchur.TerminalSound546
