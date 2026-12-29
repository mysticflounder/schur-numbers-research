/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalRun546
import ClassicalSchur.TerminalThreeTables546

/-!
# A refinement tree for sets of 23 members below 546 with few free sites

The cells, the weight and the splitting step are those of the size-25
certificate. The weight test allows for the free low sites, with one price table
for each block of possible leading sites. An interval test above 273 allows
for five free sites.
-/

namespace ClassicalSchur.TerminalThree546
open Finset TerminalChecker546 TerminalInequality546 TerminalSound546 TerminalTables546
open TerminalData546 TerminalThreeData546
open TerminalTokens546 (ltPairs)

/-- What the certificate uses about the 23 members `A` and the free sites `F`. -/
structure Few (A F : Finset ℕ) : Prop where
  card : A.card = 23
  mem : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 545 ∧ x ≠ 273
  cover : ∀ z, 1 ≤ z → z ≤ 545 → z ≠ 273 → z ∈ F ∨ z ∈ A ∨ (∃ x ∈ A, z = 546 - x) ∨
    (∃ x ∈ A, 2 * z = x) ∨ (∃ x ∈ A, z = 2 * x) ∨
    ∃ x ∈ A, ∃ y ∈ A, x < y ∧ (z = y - x ∨ z = x + y)
  high : (F.filter fun z => 273 < z).card ≤ 5
  low : ∃ x, 1 ≤ x ∧ x ≤ 272 ∧
    ∑ t ∈ F.filter (fun z => z ≤ 272), wt t ≤ 2 * cost A wt x + tailMax
  range : ∀ z ∈ F, 1 ≤ z ∧ z ≤ 545 ∧ z ≠ 273

theorem few_basic {A F : Finset ℕ} (h : Few A F) (w : ℕ → ℕ) :
    target w + ∑ p ∈ spillPairs A, w (p.1 + p.2) ≤ ∑ x ∈ A, single w x +
      ∑ p ∈ ltPairs A, (w (p.2 - p.1) + w (p.1 + p.2)) + ∑ z ∈ F, w z := by
  classical
  let small := (ltPairs A).filter fun p => ¬ 546 < p.1 + p.2
  have sub : (Icc 1 545).erase 273 ⊆ F ∪ (A ∪ (A.image (fun x => 546 - x) ∪
      ((A.filter fun x => x % 2 = 0).image (fun x => x / 2) ∪
      ((A.filter fun x => x < 273).image (fun x => 2 * x) ∪
      ((ltPairs A).biUnion (fun p => {p.2 - p.1}) ∪ small.biUnion fun p => {p.1 + p.2}))))) := by
    intro z hz
    have hz' := mem_Icc.mp (mem_erase.mp hz).2
    simp only [mem_union, mem_image, mem_biUnion, mem_singleton]
    rcases h.cover z hz'.1 hz'.2 (mem_erase.mp hz).1 with c | c | ⟨x, hx, c⟩ | ⟨x, hx, c⟩ |
      ⟨x, hx, c⟩ | ⟨x, hx, y, hy, hxy, c | c⟩
    · exact Or.inl c
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, c.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, mem_filter.mpr ⟨hx, by omega⟩, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, mem_filter.mpr ⟨hx, by omega⟩, c.symm⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(x, y), ?_, c⟩)))))
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(x, y), ?_, c⟩)))))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩, by
        change ¬ 546 < x + y; omega⟩
  have bi (S : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) :
      ∑ z ∈ S.biUnion (fun p => {g p}), w z ≤ ∑ p ∈ S, w (g p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [biUnion_insert, sum_insert ha]
      refine (sum_union_le _ _ _).trans ?_
      rw [sum_singleton]
      omega
  have t0 : target w ≤ _ := sum_le_sum_of_subset sub
  have t1 := sum_union_le F (A ∪ (A.image (fun x => 546 - x) ∪
      ((A.filter fun x => x % 2 = 0).image (fun x => x / 2) ∪
      ((A.filter fun x => x < 273).image (fun x => 2 * x) ∪
      ((ltPairs A).biUnion (fun p => {p.2 - p.1}) ∪ small.biUnion fun p => {p.1 + p.2}))))) w
  have t2 := sum_union_le A (A.image (fun x => 546 - x) ∪
      ((A.filter fun x => x % 2 = 0).image (fun x => x / 2) ∪
      ((A.filter fun x => x < 273).image (fun x => 2 * x) ∪
      ((ltPairs A).biUnion (fun p => {p.2 - p.1}) ∪ small.biUnion fun p => {p.1 + p.2})))) w
  have t3 := sum_union_le (A.image (fun x => 546 - x))
      ((A.filter fun x => x % 2 = 0).image (fun x => x / 2) ∪
      ((A.filter fun x => x < 273).image (fun x => 2 * x) ∪
      ((ltPairs A).biUnion (fun p => {p.2 - p.1}) ∪ small.biUnion fun p => {p.1 + p.2}))) w
  have t4 := sum_union_le ((A.filter fun x => x % 2 = 0).image (fun x => x / 2))
      ((A.filter fun x => x < 273).image (fun x => 2 * x) ∪
      ((ltPairs A).biUnion (fun p => {p.2 - p.1}) ∪ small.biUnion fun p => {p.1 + p.2})) w
  have t5 := sum_union_le ((A.filter fun x => x < 273).image (fun x => 2 * x))
      ((ltPairs A).biUnion (fun p => {p.2 - p.1}) ∪ small.biUnion fun p => {p.1 + p.2}) w
  have t6 := sum_union_le ((ltPairs A).biUnion (fun p => {p.2 - p.1}))
      (small.biUnion fun p => {p.1 + p.2}) w
  have s1 := sum_image_le A (fun x => 546 - x) w
  have s2 := sum_image_le (A.filter fun x => x % 2 = 0) (fun x => x / 2) w
  have s3 := sum_image_le (A.filter fun x => x < 273) (fun x => 2 * x) w
  have s4 := bi (ltPairs A) fun p => p.2 - p.1
  have s5 := bi small fun p => p.1 + p.2
  have s6 := sum_filter_add_sum_filter_not (ltPairs A) (fun p => 546 < p.1 + p.2)
    (fun p => w (p.1 + p.2))
  have h1 : ∑ x ∈ A, single w x = (∑ x ∈ A, w x) + (∑ x ∈ A, w (546 - x)) +
      (∑ x ∈ A.filter (fun x => x % 2 = 0), w (x / 2)) +
      ∑ x ∈ A.filter (fun x => x < 273), w (2 * x) := by
    simp only [single, sum_add_distrib, sum_filter]
  rw [sum_add_distrib, h1]
  change ∑ p ∈ spillPairs A, w (p.1 + p.2) + ∑ p ∈ small, w (p.1 + p.2) = _ at s6
  omega

private theorem swap {M : Type*} [AddCommMonoid M] (A : Finset ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ (A ×ˢ A).filter (fun p => p.2 < p.1), f p =
      ∑ p ∈ ltPairs A, f (p.2, p.1) := by
  refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [ltPairs, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · rintro ⟨a, b⟩ hp
    refine ⟨(b, a), ?_, rfl⟩
    simp only [ltPairs, mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · intro p _
    rfl

private theorem square (A : Finset ℕ) (c : ℕ → ℤ) : (∑ x ∈ A, c x) * (∑ x ∈ A, c x) =
    ∑ x ∈ A, c x * c x + 2 * ∑ p ∈ ltPairs A, c p.1 * c p.2 := by
  rw [sum_mul_sum, ← sum_product']
  have e1 := sum_filter_add_sum_filter_not (A ×ˢ A) (fun p => p.1 < p.2)
    (fun p => c p.1 * c p.2)
  have e2 := sum_filter_add_sum_filter_not ((A ×ˢ A).filter fun p => ¬ p.1 < p.2)
    (fun p => p.2 < p.1) (fun p => c p.1 * c p.2)
  have e3' : ((A ×ˢ A).filter fun p => ¬ p.1 < p.2).filter (fun p => p.2 < p.1) =
      (A ×ˢ A).filter fun p => p.2 < p.1 := by
    rw [filter_filter]
    exact filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have e3 : ∑ p ∈ ((A ×ˢ A).filter fun p => ¬ p.1 < p.2).filter (fun p => p.2 < p.1),
      c p.1 * c p.2 = ∑ p ∈ ltPairs A, c p.1 * c p.2 := by
    rw [e3', swap]
    exact sum_congr rfl fun p _ => mul_comm _ _
  have e4 : ∑ p ∈ ((A ×ˢ A).filter fun p => ¬ p.1 < p.2).filter (fun p => ¬ p.2 < p.1),
      c p.1 * c p.2 = ∑ x ∈ A, c x * c x := by
    refine (sum_bij (fun x _ => (x, x)) ?_ ?_ ?_ ?_).symm
    · intro x hx
      simp [hx]
    · intro x _ y _ h
      exact (Prod.mk.inj h).1
    · rintro ⟨a, b⟩ hp
      simp only [mem_filter, mem_product] at hp
      have : a = b := by omega
      exact ⟨a, hp.1.1.1, by rw [this]⟩
    · intro x _
      rfl
  change ∑ p ∈ ltPairs A, c p.1 * c p.2 + _ = _ at e1
  linarith

/-- The weighted inequality with the free sites on the right. -/
theorem few_weighted {A F : Finset ℕ} (h : Few A F) :
    8 * (target wt : ℤ) - 4232 * 1000002 +
        8 * (∑ p ∈ spillPairs A, wt (p.1 + p.2) : ℕ) ≤
      ∑ x ∈ A, price wt 1000000 0 0 x + 8 * (∑ z ∈ F, wt z : ℕ) := by
  have h0 := few_basic h wt
  let c : ℕ → ℤ := fun x => 1000000 - wt x
  let G : ℕ × ℕ → ℤ := fun p => (wt (p.2 - p.1) : ℤ) + wt (p.1 + p.2)
  have hlt : ∀ p ∈ ltPairs A, 1000000 * G p ≤
      2 * 1000000 * 1000002 - 2 * (c p.1 * c p.2) := by
    intro p hp
    simp only [ltPairs, mem_filter, mem_product] at hp
    have := pairBound p.1 p.2 (h.mem _ hp.1.1).1 hp.2.le (h.mem _ hp.1.2).2.1
    simp only [G, c]
    linarith
  have hdiag : ∀ x ∈ A, 1000000 * (wt (2 * x) : ℤ) ≤
      2 * 1000000 * 1000002 - 2 * (c x * c x) := by
    intro x hx
    have h1 := h.mem _ hx
    have h2 := pairBound x x h1.1 le_rfl h1.2.1
    have h3 : 0 ≤ (1000000 : ℤ) * (wt (x - x) : ℤ) := by positivity
    rw [← two_mul] at h2
    simp only [c]
    linarith
  have sq := square A c
  have hcard := TerminalTokens546.ltPairs_card A
  rw [h.card] at hcard
  have s1 := sum_le_sum hlt
  have s2 := sum_le_sum hdiag
  rw [← mul_sum, sum_sub_distrib, sum_const, ← mul_sum, nsmul_eq_mul] at s1 s2
  rw [h.card] at s2
  rw [show ((ltPairs A).card : ℤ) = 253 by omega] at s1
  have pos : 0 ≤ (∑ x ∈ A, c x) * (∑ x ∈ A, c x) := mul_self_nonneg _
  have key : 8 * ∑ p ∈ ltPairs A, G p + 4 * ∑ x ∈ A, (wt (2 * x) : ℤ) ≤ 4232 * 1000002 := by
    push_cast at s2
    linarith
  have hp : ∑ x ∈ A, price wt 1000000 0 0 x = 8 * ((∑ x ∈ A, single wt x : ℕ) : ℤ) -
      4 * ∑ x ∈ A, (wt (2 * x) : ℤ) := by
    push_cast
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [price, single]
    push_cast
    split <;> split <;> ring
  rw [hp]
  zify at h0
  push_cast at h0 ⊢
  simp only [G] at key
  linarith

theorem free_weight {A F : Finset ℕ} (h : Few A F) :
    ∃ x, 1 ≤ x ∧ x ≤ 272 ∧ ∑ z ∈ F, wt z ≤ 5 * highMax + 2 * cost A wt x + tailMax := by
  obtain ⟨x, h1, h2, h3⟩ := h.low
  refine ⟨x, h1, h2, ?_⟩
  have e := sum_filter_add_sum_filter_not F (fun z => z ≤ 272) wt
  have e' : F.filter (fun z => ¬ z ≤ 272) = F.filter fun z => 273 < z :=
    filter_congr fun z hz => by have := h.range z hz; omega
  rw [e'] at e
  have k := sum_le_card_nsmul (F.filter fun z => 273 < z) wt highMax fun z hz => by
    have hz := mem_filter.mp hz
    exact high_le (by omega) (h.range z hz.1).2.1
  rw [smul_eq_mul] at k
  rw [← e]
  refine (Nat.add_le_add h3 (k.trans (Nat.mul_le_mul_right highMax h.high))).trans (le_of_eq ?_)
  ring

/-! ### The checker -/

noncomputable def threePrice (L : List ℕ) : Bool :=
  allBelow 16 fun b => priceKill (priceOf b) (lane goals 32 b) L 0

noncomputable def threeWindow (a b : ℕ) (L : List ℕ) : Bool :=
  force (Nat.succ (Nat.div (Nat.mul 546 a) 16)) fun l =>
  force (Nat.min 545 (Nat.div (Nat.mul 546 b) 16)) fun r =>
    and (Nat.ble 274 l) (Nat.ble (Nat.add 6 (windowSum l r L)) (demand l r))

noncomputable def threeStep (x : ℕ) (L : List ℕ) (rest : List State) : List State :=
  force (Nat.mod x 4) fun op => force (Nat.div x 4) fun g =>
  cond (Nat.beq op 0) (cond (threePrice L) rest ((L, 0) :: rest)) <|
  cond (Nat.beq op 1)
    (cond (threeWindow (Nat.mod g 32) (Nat.div g 32) L) rest ((L, 0) :: rest)) <|
  List.rec (motive := fun _ => List State) ((L, 0) :: rest) (fun c suf _ =>
    force (cid c) fun i => force (cnt c) fun m =>
      cond (Nat.ble i 31) (children (L.take g) suf i m 0 rest) ((L, 0) :: rest)) (L.drop g)

noncomputable def threeRun (fuel : ℕ) : ℕ → List State → List State :=
  Nat.rec (motive := fun _ => ℕ → List State → List State) (fun _ st => st)
    (fun _ ih t st => List.rec (motive := fun _ => List State) []
      (fun top rest _ => forceList top.1 fun L =>
        force (Nat.shiftRight t 24) fun t' =>
          ih t' (threeStep (Nat.mod t 16777216) L rest)) st) fuel

/-- One state for each number of members above 273. -/
def roots : List State := (List.range 24).map fun q => (cell 2 (23 - q) ++ (cell 3 q ++ []), 0)

theorem closes : (threeRun tokenCount tokens roots).isEmpty = true := by decide +kernel

/-! ### Soundness -/

private theorem spill_le (L : List ℕ) (A : Finset ℕ) (h : Part A L) :
    spillSum L ≤ 8 * ∑ p ∈ spillPairs A, wt (p.1 + p.2) := by
  refine (spillSum_le L A h).trans (le_of_eq ?_)
  rw [spillPairs, sum_filter, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  change (if 546 < p.1 + p.2 then 8 * wt (p.1 + p.2) else 0) = _
  split <;> simp

private theorem target_ind {l r : ℕ} (hl : 1 ≤ l) (hr : r ≤ 545) :
    demand l r ≤ target fun z => if l ≤ z ∧ z ≤ r then 1 else 0 := by
  have h1 : (target fun z => if l ≤ z ∧ z ≤ r then 1 else 0) = ((Icc l r).erase 273).card := by
    unfold target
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

theorem threePrice_sound {A F : Finset ℕ} (hA : Few A F) {L : List ℕ} (h : Part A L) :
    threePrice L = false := by
  rw [Bool.eq_false_iff]
  intro hk
  obtain ⟨x, x1, x2, hx⟩ := free_weight hA
  set b := (x - 1) / 17
  have hb : b < 16 := by omega
  have hc := Nat.le_of_ble_eq_true (allBelow_spec hk b hb)
  simp only [Nat.add_eq, Nat.succ_eq_add_one, Nat.add_zero] at hc
  have hw := few_weighted hA
  have hs := spill_le L A h
  have hp := priceSum_ge (T := tiltOf b) (P := priceOf b)
    (fun a c d e => price_le hb a c d e) L A (by rw [hA.card]; norm_num) h
  have hg := goal_le (b := b) (x := x) hb (by omega) (by omega)
  have ht : ∑ y ∈ A, (price wt 1000000 0 0 y + 8000000 +
      16 * ((if y < 2 * x then wt (Nat.dist x y) else 0 : ℕ) : ℤ)) ≤
        ((∑ y ∈ A, lane (tiltOf b) 32 y : ℕ) : ℤ) := by
    push_cast
    refine sum_le_sum fun y hy => ?_
    have := tilt_ge (b := b) (x := x) hb (by omega) (by omega) (hA.mem y hy).1 (hA.mem y hy).2.1
    push_cast at this
    exact this
  rw [sum_add_distrib, sum_add_distrib, sum_const, hA.card, ← mul_sum, ← Nat.cast_sum,
    nsmul_eq_mul] at ht
  have hcost : cost A wt x = lead x + ∑ y ∈ A, if y < 2 * x then wt (Nat.dist x y) else 0 := rfl
  rw [hcost] at hx
  generalize (∑ y ∈ A, if y < 2 * x then wt (Nat.dist x y) else 0) = D at *
  generalize ∑ p ∈ spillPairs A, wt (p.1 + p.2) = O at *
  generalize ∑ x ∈ A, price wt 1000000 0 0 x = P at *
  generalize ∑ z ∈ F, wt z = Z at *
  generalize ∑ y ∈ A, lane (tiltOf b) 32 y = Y at *
  push_cast at ht
  omega

theorem threeWindow_sound {A F : Finset ℕ} (hA : Few A F) {L : List ℕ} (h : Part A L)
    (a b : ℕ) : threeWindow a b L = false := by
  rw [Bool.eq_false_iff]
  intro hc
  simp only [threeWindow, force_eq, Bool.and_eq_true] at hc
  obtain ⟨hl, hc⟩ := hc
  have hl := Nat.le_of_ble_eq_true hl
  have hc := Nat.le_of_ble_eq_true hc
  simp only [Nat.add_eq] at hc
  set l := Nat.succ (Nat.div (Nat.mul 546 a) 16)
  set r := Nat.min 545 (Nat.div (Nat.mul 546 b) 16)
  let ind : ℕ → ℕ := fun z => if l ≤ z ∧ z ≤ r then 1 else 0
  have h1 : ∑ x ∈ A, single ind x +
      ∑ p ∈ ltPairs A, (ind (p.2 - p.1) + ind (p.1 + p.2)) ≤ windowSum l r L :=
    windowSum_ge l r L A h
  have h2 := few_basic hA ind
  have h3 : demand l r ≤ target ind := target_ind (Nat.succ_pos _) (Nat.min_le_left _ _)
  have h4 : ∑ z ∈ F, ind z ≤ 5 := by
    refine le_trans ?_ hA.high
    rw [card_eq_sum_ones, sum_filter]
    refine sum_le_sum fun z _ => ?_
    simp only [ind]
    split <;> split <;> omega
  omega

def Alive (A : Finset ℕ) (st : List State) : Prop := ∃ s ∈ st, Part A s.1

private theorem alive_cons {A : Finset ℕ} {s : State} {st : List State} :
    Alive A (s :: st) ↔ Part A s.1 ∨ Alive A st := by
  simp [Alive]

theorem threeStep_sound {A F : Finset ℕ} (hA : Few A F) {x : ℕ} {L : List ℕ} {ch : ℕ}
    {rest : List State} (h : Alive A ((L, ch) :: rest)) : Alive A (threeStep x L rest) := by
  have h0 : Alive A ((L, 0) :: rest) := by
    rw [alive_cons] at h ⊢
    exact h
  have cnd {p : Bool} {s t : List State} (hs : p = true → Alive A s) (ht : Alive A t) :
      Alive A (cond p s t) := by
    cases p
    · exact ht
    · exact hs rfl
  unfold threeStep
  simp only [force_eq]
  rcases alive_cons.mp h with hL | hrest
  · refine cnd (fun _ => cnd (fun k => ?_) h0) (cnd (fun _ => cnd (fun k => ?_) h0) ?_)
    · exact absurd ((threePrice_sound hA hL).symm.trans k) Bool.false_ne_true
    · exact absurd ((threeWindow_sound hA hL _ _).symm.trans k) Bool.false_ne_true
    · cases hd : L.drop (Nat.div x 4) with
      | nil => exact h0
      | cons c suf =>
        refine cnd (fun hi => ?_) h0
        have hL' := hL
        change Part A L at hL'
        rw [← List.take_append_drop (Nat.div x 4) L, hd] at hL'
        obtain ⟨k, k1, k2, k3⟩ := child_sound (Nat.le_of_ble_eq_true hi) _ _ hL'
        refine ⟨(_, 0), ?_, k3⟩
        simp only [children, force_eq]
        refine List.mem_append_left _ (List.mem_map.mpr
          ⟨k - (cnt c - half (cid c)), List.mem_range.mpr ?_, ?_⟩)
        · change _ < min (cnt c) (half (cid c)) + 1 - (cnt c - half (cid c))
          omega
        · change (child _ _ _ _ (cnt c - half (cid c) + _), 0) = _
          rw [show cnt c - half (cid c) + (k - (cnt c - half (cid c))) = k by omega]
          rfl
  · refine cnd (fun _ => cnd (fun _ => hrest) h0) (cnd (fun _ => cnd (fun _ => hrest) h0) ?_)
    cases L.drop (Nat.div x 4) with
    | nil => exact h0
    | cons c suf =>
      refine cnd (fun _ => ?_) h0
      obtain ⟨s, hs, h⟩ := hrest
      exact ⟨s, by simp only [children, force_eq]; exact List.mem_append_right _ hs, h⟩

theorem threeRun_sound {A F : Finset ℕ} (hA : Few A F) (fuel : ℕ) :
    ∀ (t : ℕ) (st : List State), Alive A st → Alive A (threeRun fuel t st) := by
  induction fuel with
  | zero => intro t st h; exact h
  | succ n ih =>
    intro t st h
    cases st with
    | nil => obtain ⟨s, hs, _⟩ := h; simp at hs
    | cons s rest =>
      change Alive A (forceList s.1 fun L =>
        force (Nat.shiftRight t 24) fun t' =>
          threeRun n t' (threeStep (Nat.mod t 16777216) L rest))
      simp only [forceList_eq, force_eq]
      exact ih _ _ (threeStep_sound hA h)

theorem not_few {A F : Finset ℕ} (hA : Few A F) : False := by
  obtain ⟨r1, r2, r3, r4⟩ := root_ok
  have hsum := card_filter_add_card_filter_not (s := A) (fun x => x ≤ 272)
  simp only [not_le] at hsum
  rw [hA.card] at hsum
  set q := (A.filter fun x => 272 < x).card
  have hp : Part A (cell 2 (23 - q) ++ (cell 3 q ++ [])) := by
    refine part_cell (by norm_num) (by norm_num) (by omega) ?_ ?_ (by rw [r2]; omega) ?_
    · intro d hd
      rw [List.append_nil] at hd
      rw [mem_cell (by omega) hd, r2, r3]
      norm_num
    · intro x hx
      rw [r1]
      exact (hA.mem x hx).1
    · rw [r2]
      refine part_cell (by norm_num) (by norm_num) (by omega) (by simp) ?_ ?_ ?_
      · intro x hx
        have hx := mem_filter.mp hx
        have := hA.mem x hx.1
        omega
      · rw [r4, filter_true_of_mem fun x hx => (hA.mem x (mem_filter.mp hx).1).2.1]
      · change filter _ _ = ∅
        rw [r4, filter_eq_empty_iff]
        intro x hx
        have := hA.mem x (mem_filter.mp hx).1
        omega
  have h := threeRun_sound hA tokenCount tokens roots
    ⟨_, List.mem_map.mpr ⟨q, List.mem_range.mpr (by omega), rfl⟩, hp⟩
  rw [List.isEmpty_iff.mp closes] at h
  obtain ⟨s, hs, _⟩ := h
  simp at hs

end ClassicalSchur.TerminalThree546
