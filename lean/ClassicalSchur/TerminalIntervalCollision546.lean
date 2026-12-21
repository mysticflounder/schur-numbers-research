/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalGeometricSaturated546
import ClassicalSchur.TerminalGeometricProfiles546

namespace ClassicalSchur.TerminalIntervalCollision546

open Finset
namespace IntervalBounds

/-- Integer interval containment gives a finite-cardinality bound. -/
theorem card_interval (S : Finset ℕ) (lo hi : ℕ)
    (hlo : lo ≤ hi) (hsub : S ⊆ Icc lo hi) :
    S.card ≤ hi + 1 - lo := by
  have h := card_le_card hsub
  simpa only [Nat.card_Icc] using h

/-- A sum of elements from two nonempty intervals lies in their sum interval. -/
theorem sum_interval (x y u v p q : ℕ)
    (hx : x ≤ p ∧ p ≤ y) (hu : u ≤ q ∧ q ≤ v) :
    x + u ≤ p + q ∧ p + q ≤ y + v := by omega

/-- A positive difference lies in the difference interval. The hypothesis
    `v ≤ x` prevents truncation at zero. -/
theorem diff_interval (x y u v p q : ℕ)
    (hx : x ≤ p ∧ p ≤ y) (hu : u ≤ q ∧ q ≤ v) (hpos : v ≤ x) :
    x - v ≤ p - q ∧ p - q ≤ y - u := by omega

/-- Length of the sum interval, in terms of high diameter and low length. -/
theorem sum_length (x y u v : ℕ) (hxy : x ≤ y) (huv : u ≤ v) :
    (y + v + 1) - (x + u) = (y-x) + (v-u+1) := by omega

/-- The difference interval has the same length when all differences are positive. -/
theorem diff_length (x y u v : ℕ) (hxy : x ≤ y) (huv : u ≤ v)
    (hpos : v ≤ x) :
    (y-u+1) - (x-v) = (y-x) + (v-u+1) := by omega

/-- All pairwise sums from two bounded intervals occupy at most the sum of
    the first diameter and the second interval length. -/
theorem sum_image_card (H C : Finset ℕ) (x y u v : ℕ)
    (hxy : x ≤ y) (huv : u ≤ v)
    (hH : ∀ p ∈ H, x ≤ p ∧ p ≤ y)
    (hC : ∀ q ∈ C, u ≤ q ∧ q ≤ v) :
    ((H ×ˢ C).image fun p => p.1 + p.2).card ≤ (y-x) + (v-u+1) := by
  apply le_trans (card_interval _ (x+u) (y+v) (by omega) ?_) ?_
  · intro z hz
    obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    exact mem_Icc.mpr (sum_interval x y u v p q (hH p hp) (hC q hq))
  · exact le_of_eq (sum_length x y u v hxy huv)

/-- Difference-image counting with explicit prevention of Nat subtraction
    truncation. -/
theorem diff_image_card (H C : Finset ℕ) (x y u v : ℕ)
    (hxy : x ≤ y) (huv : u ≤ v) (hpos : v ≤ x)
    (hH : ∀ p ∈ H, x ≤ p ∧ p ≤ y)
    (hC : ∀ q ∈ C, u ≤ q ∧ q ≤ v) :
    ((H ×ˢ C).image fun p => p.1 - p.2).card ≤ (y-x) + (v-u+1) := by
  apply le_trans (card_interval _ (x-v) (y-u) (by omega) ?_) ?_
  · intro z hz
    obtain ⟨⟨p,q⟩, hpq, rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    exact mem_Icc.mpr (diff_interval x y u v p q (hH p hp) (hC q hq) hpos)
  · exact le_of_eq (diff_length x y u v hxy huv hpos)

/-- Counting two mixed sum intervals, two mixed difference intervals and the
    two possible high low-low sum intervals gives the stated budget. -/
theorem budget (k m h w a b : ℕ)
    (hk : k = 1 + m + h) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcover : 272 ≤ h + m + 2*(w+a) + 2*(w+b) + (a+b-1) + (2*b-1)) :
    275 ≤ k + 4*w + 3*a + 5*b := by omega

/-- When one entire mixed sign misses the high interval the budget tightens. -/
theorem strip_budget (k m h w a b : ℕ)
    (hk : k = 1 + m + h) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcover : 272 ≤ h + m + (w+a) + (w+b) + (a+b-1) + (2*b-1)) :
    275 ≤ k + 2*w + 2*a + 4*b := by omega

end IntervalBounds
open Finset
namespace IntervalCases

def inLow (u v a b n : ℕ) : Prop := (u ≤ n ∧ n ≤ v) ∨ (a ≤ n ∧ n ≤ b)
def inHigh (x y n : ℕ) : Prop := x ≤ n ∧ n ≤ y

def sumCover (u v a b x y z : ℕ) : Prop :=
  (u+a ≤ z ∧ z ≤ v+b) ∨ (2*a ≤ z ∧ z ≤ 2*b) ∨
  (x+u ≤ z ∧ z ≤ y+v) ∨ (x+a ≤ z ∧ z ≤ y+b)

def diffCover (u v a b x y z : ℕ) : Prop :=
  (x-v ≤ z ∧ z ≤ y-u) ∨ (x-b ≤ z ∧ z ≤ y-a)

/-- A high sum blocker either uses one low and one high point, or two
    low points from intervals which together reach the high range. -/
theorem sum_case (u v a b x y p q z : ℕ)
    (hu : 1 ≤ u) (hv : v ≤ 135) (ha : 136 ≤ a) (hb : b ≤ 272)
    (hx : 274 ≤ x) (hy : y ≤ 545) (hz : 274 ≤ z ∧ z ≤ 545)
    (hp : p = 546 ∨ inLow u v a b p ∨ inHigh x y p)
    (hq : q = 546 ∨ inLow u v a b q ∨ inHigh x y q)
    (hsum : p+q=z) : sumCover u v a b x y z := by
  simp only [inLow, inHigh] at hp hq
  simp only [sumCover]
  rcases hp with hp | (hp | hp) | hp <;> rcases hq with hq | (hq | hq) | hq <;> omega

/-- A high difference blocker is a reflection of a low point around 546,
    or a difference of a high and a low point. -/
theorem diff_case (u v a b x y p q z : ℕ)
    (hu : 1 ≤ u) (hv : v ≤ 135) (ha : 136 ≤ a) (hb : b ≤ 272)
    (hx : 274 ≤ x) (hy : y ≤ 545) (hz : 274 ≤ z ∧ z ≤ 545)
    (hp : p = 546 ∨ inLow u v a b p ∨ inHigh x y p)
    (hq : q = 546 ∨ inLow u v a b q ∨ inHigh x y q)
    (hdiff : p+z=q) :
    (p = 546-z ∧ inLow u v a b p) ∨ diffCover u v a b x y z := by
  simp only [inLow, inHigh] at hp hq ⊢
  simp only [diffCover]
  rcases hp with hp | (hp | hp) | hp <;> rcases hq with hq | (hq | hq) | hq <;> omega

/-- Cardinality of a target covered by its own high sites and seven other
    families. No disjointness assumption is needed. -/
theorem eight_cover_card (T H M S1 D1 S2 D2 P Q : Finset ℕ)
    (hcover : T ⊆ (((((((H ∪ M) ∪ S1) ∪ D1) ∪ S2) ∪ D2) ∪ P) ∪ Q)) :
    T.card ≤ H.card + M.card + S1.card + D1.card + S2.card + D2.card + P.card + Q.card := by
  have hc := card_le_card hcover
  have h1 := card_union_le H M
  have h2 := card_union_le (H ∪ M) S1
  have h3 := card_union_le ((H ∪ M) ∪ S1) D1
  have h4 := card_union_le (((H ∪ M) ∪ S1) ∪ D1) S2
  have h5 := card_union_le ((((H ∪ M) ∪ S1) ∪ D1) ∪ S2) D2
  have h6 := card_union_le (((((H ∪ M) ∪ S1) ∪ D1) ∪ S2) ∪ D2) P
  have h7 := card_union_le ((((((H ∪ M) ∪ S1) ∪ D1) ∪ S2) ∪ D2) ∪ P) Q
  omega

end IntervalCases

namespace IntervalIntegration
open Finset IntervalBounds IntervalCases

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The generic high-cover argument, under explicit interval bounds on C and H. -/
theorem interval_cover (C H : Finset ℕ) (u v a b x y : ℕ)
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 135)
    (ha : 136 ≤ a) (hab : a ≤ b) (hb : b ≤ 272)
    (hx : 274 ≤ x) (hxy : x ≤ y) (hy : y ≤ 545)
    (hc : ∀ z ∈ C, inLow u v a b z)
    (hh : ∀ z ∈ H, inHigh x y z)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ p ∈ insert 546 (C ∪ H), ∃ q ∈ insert 546 (C ∪ H), p+q=z) ∨
      (∃ p ∈ insert 546 (C ∪ H), ∃ q ∈ insert 546 (C ∪ H), p+z=q)) :
    272 ≤ H.card + C.card + 2*((y-x)+(v-u+1)) + 2*((y-x)+(b-a+1)) +
      ((v-u+1)+(b-a+1)-1) + (2*(b-a+1)-1) := by
  let M := C.image (546 - ·)
  let S1 := Icc (x+u) (y+v)
  let D1 := Icc (x-v) (y-u)
  let S2 := Icc (x+a) (y+b)
  let D2 := Icc (x-b) (y-a)
  let P := Icc (u+a) (v+b)
  let Q := Icc (2*a) (2*b)
  have classify : ∀ p ∈ insert 546 (C ∪ H),
      p = 546 ∨ inLow u v a b p ∨ inHigh x y p := by
    intro p hp
    rcases mem_insert.mp hp with hp | hp
    · exact Or.inl hp
    · rcases mem_union.mp hp with hp | hp
      · exact Or.inr (Or.inl (hc p hp))
      · exact Or.inr (Or.inr (hh p hp))
  have hs : Icc 274 545 ⊆ (((((((H ∪ M) ∪ S1) ∪ D1) ∪ S2) ∪ D2) ∪ P) ∪ Q) := by
    intro z hz
    have hz' := mem_Icc.mp hz
    by_cases hzH : z ∈ H
    · simp [hzH]
    · have hzN : z ∈ Icc 274 545 \ H := mem_sdiff.mpr ⟨hz,hzH⟩
      rcases hcover z hzN with ⟨p,hp,q,hq,he⟩ | ⟨p,hp,q,hq,he⟩
      · have h := sum_case u v a b x y p q z hu hv ha hb hx hy hz' (classify p hp) (classify q hq) he
        simp only [sumCover] at h
        rcases h with hp | hq | hs1 | hs2
        · have hzP : z ∈ P := mem_Icc.mpr hp
          simp [hzP]
        · have hzQ : z ∈ Q := mem_Icc.mpr hq
          simp [hzQ]
        · have hzS1 : z ∈ S1 := mem_Icc.mpr hs1
          simp [hzS1]
        · have hzS2 : z ∈ S2 := mem_Icc.mpr hs2
          simp [hzS2]
      · have h := diff_case u v a b x y p q z hu hv ha hb hx hy hz' (classify p hp) (classify q hq) he
        rcases h with ⟨hpz, hpL⟩ | hd
        · have hpC : p ∈ C := by
            rcases mem_insert.mp hp with hp | hp
            · simp only [inLow] at hpL
              omega
            · rcases mem_union.mp hp with hpC | hpH
              · exact hpC
              · have hpH' := hh p hpH
                simp only [inHigh, inLow] at hpH' hpL
                omega
          have hzM : z ∈ M := by
            apply mem_image.mpr
            refine ⟨p,hpC,?_⟩
            omega
          simp [hzM]
        · simp only [diffCover] at hd
          rcases hd with hd1 | hd2
          · have hzD1 : z ∈ D1 := mem_Icc.mpr hd1
            simp [hzD1]
          · have hzD2 : z ∈ D2 := mem_Icc.mpr hd2
            simp [hzD2]
  have hcount := eight_cover_card _ H M S1 D1 S2 D2 P Q hs
  have hm : M.card ≤ C.card := card_image_le
  have ht : (Icc 274 545).card = 272 := by decide
  rw [ht] at hcount
  dsimp [S1,D1,S2,D2,P,Q] at hcount
  simp only [Nat.card_Icc] at hcount
  omega


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- The generic high-cover argument, under explicit interval bounds on C and H. -/
theorem interval_cover_strip (C H : Finset ℕ) (u v a b x y : ℕ)
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 135)
    (ha : 136 ≤ a) (hab : a ≤ b) (hb : b ≤ 272)
    (hx : 274 ≤ x) (hxy : x ≤ y) (hy : y ≤ 545)
    (hc : ∀ z ∈ C, inLow u v a b z)
    (hh : ∀ z ∈ H, inHigh x y z)
    (hstrip : y ≤ 273+u ∨ 546 ≤ x+u)
    (hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ p ∈ insert 546 (C ∪ H), ∃ q ∈ insert 546 (C ∪ H), p+q=z) ∨
      (∃ p ∈ insert 546 (C ∪ H), ∃ q ∈ insert 546 (C ∪ H), p+z=q)) :
    272 ≤ H.card + C.card + ((y-x)+(v-u+1)) + ((y-x)+(b-a+1)) +
      ((v-u+1)+(b-a+1)-1) + (2*(b-a+1)-1) := by
  let M := C.image (546 - ·)
  let S1 := if y ≤ 273+u then Icc (x+u) (y+v) else ∅
  let D1 := if y ≤ 273+u then ∅ else Icc (x-v) (y-u)
  let S2 := if y ≤ 273+u then Icc (x+a) (y+b) else ∅
  let D2 := if y ≤ 273+u then ∅ else Icc (x-b) (y-a)
  let P := Icc (u+a) (v+b)
  let Q := Icc (2*a) (2*b)
  have classify : ∀ p ∈ insert 546 (C ∪ H),
      p = 546 ∨ inLow u v a b p ∨ inHigh x y p := by
    intro p hp
    rcases mem_insert.mp hp with hp | hp
    · exact Or.inl hp
    · rcases mem_union.mp hp with hp | hp
      · exact Or.inr (Or.inl (hc p hp))
      · exact Or.inr (Or.inr (hh p hp))
  have hs : Icc 274 545 ⊆ (((((((H ∪ M) ∪ S1) ∪ D1) ∪ S2) ∪ D2) ∪ P) ∪ Q) := by
    intro z hz
    have hz' := mem_Icc.mp hz
    by_cases hzH : z ∈ H
    · simp [hzH]
    · have hzN : z ∈ Icc 274 545 \ H := mem_sdiff.mpr ⟨hz,hzH⟩
      rcases hcover z hzN with ⟨p,hp,q,hq,he⟩ | ⟨p,hp,q,hq,he⟩
      · have h := sum_case u v a b x y p q z hu hv ha hb hx hy hz' (classify p hp) (classify q hq) he
        simp only [sumCover] at h
        rcases h with hp | hq | hs1 | hs2
        · have hzP : z ∈ P := mem_Icc.mpr hp
          simp [hzP]
        · have hzQ : z ∈ Q := mem_Icc.mpr hq
          simp [hzQ]
        · have hzS1 : z ∈ S1 := by
            by_cases hl : y ≤ 273+u
            · simp [S1,hl,mem_Icc,hs1]
            · rcases hstrip with h | h <;> omega
          simp [hzS1]
        · have hzS2 : z ∈ S2 := by
            by_cases hl : y ≤ 273+u
            · simp [S2,hl,mem_Icc,hs2]
            · rcases hstrip with h | h <;> omega
          simp [hzS2]
      · have h := diff_case u v a b x y p q z hu hv ha hb hx hy hz' (classify p hp) (classify q hq) he
        rcases h with ⟨hpz, hpL⟩ | hd
        · have hpC : p ∈ C := by
            rcases mem_insert.mp hp with hp | hp
            · simp only [inLow] at hpL
              omega
            · rcases mem_union.mp hp with hpC | hpH
              · exact hpC
              · have hpH' := hh p hpH
                simp only [inHigh, inLow] at hpH' hpL
                omega
          have hzM : z ∈ M := by
            apply mem_image.mpr
            refine ⟨p,hpC,?_⟩
            omega
          simp [hzM]
        · simp only [diffCover] at hd
          rcases hd with hd1 | hd2
          · have hzD1 : z ∈ D1 := by
              by_cases hl : y ≤ 273+u
              · omega
              · simp [D1,hl,mem_Icc,hd1]
            simp [hzD1]
          · have hzD2 : z ∈ D2 := by
              by_cases hl : y ≤ 273+u
              · omega
              · simp [D2,hl,mem_Icc,hd2]
            simp [hzD2]
  have hcount := eight_cover_card _ H M S1 D1 S2 D2 P Q hs
  have hm : M.card ≤ C.card := card_image_le
  have ht : (Icc 274 545).card = 272 := by decide
  rw [ht] at hcount
  dsimp [S1,D1,S2,D2,P,Q] at hcount
  by_cases hl : y ≤ 273+u <;> simp only [hl, ite_true, ite_false, card_empty, Nat.card_Icc] at hcount <;> omega


end IntervalIntegration

namespace IntervalMaximal
open Finset IntervalCases IntervalBounds IntervalIntegration
open ClassicalSchur.TerminalInsert546 ClassicalSchur.TerminalGeometricProfiles546

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Any maximal terminal set obeys the interval-cover budget. The supplied
    high interval can be any enclosure, so its width need not be minimal. -/
theorem maximal_cover (B : Finset ℕ) (u v a b x y : ℕ)
    (hB : ∀ z ∈ B, 1 ≤ z ∧ z ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 135)
    (ha : 136 ≤ a) (hab : a ≤ b) (hb : b ≤ 272)
    (hx : 274 ≤ x) (hxy : x ≤ y) (hy : y ≤ 545)
    (hc : ∀ z ∈ B, z ≤ 272 → inLow u v a b z)
    (hh : ∀ z ∈ B, 274 ≤ z → z ≤ 545 → inHigh x y z) :
    275 ≤ B.card + 4*(y-x) + 3*(v-u+1) + 5*(b-a+1) := by
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun z => 274 ≤ z ∧ z ≤ 545)
  have hmid : 273 ∉ B := by
    intro hm
    exact hs 273 hm 273 hm (by simpa using ht)
  have heq : B = insert 546 (C ∪ H) := by
    ext z
    constructor
    · intro hz
      have hbounds := hB z hz
      by_cases he : z = 546
      · exact mem_insert.mpr (Or.inl he)
      by_cases hl : z ≤ 272
      · exact mem_insert.mpr (Or.inr (mem_union_left _ (mem_filter.mpr ⟨hz,hl⟩)))
      have hne : z ≠ 273 := by intro he; subst z; exact hmid hz
      exact mem_insert.mpr (Or.inr (mem_union_right _ (mem_filter.mpr ⟨hz,by omega⟩)))
    · intro hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ht
      · rcases mem_union.mp hz with hz | hz <;> exact (mem_filter.mp hz).1
  have hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ p ∈ insert 546 (C ∪ H), ∃ q ∈ insert 546 (C ∪ H), p+q=z) ∨
      (∃ p ∈ insert 546 (C ∪ H), ∃ q ∈ insert 546 (C ∪ H), p+z=q) := by
    intro z hz
    have hzi := mem_Icc.mp (mem_sdiff.mp hz).1
    have hnot : z ∉ B := by
      intro hzB
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzB,hzi⟩)
    have hi := hmax z (by omega) (by omega) hnot
    rcases insertion_obstruction (fun x hx => (hB x hx).1) hs (show 1 ≤ z by omega) hi with
      ⟨p,hp,q,hq,he⟩ | ⟨p,hp,q,hq,he⟩ | hd
    · exact Or.inl ⟨p,heq ▸ hp,q,heq ▸ hq,he⟩
    · exact Or.inr ⟨p,heq ▸ hp,q,heq ▸ hq,he⟩
    · have := (hB (2*z) hd).2
      omega
  have hc' : ∀ z ∈ C, inLow u v a b z := by
    intro z hz
    exact hc z (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have hh' : ∀ z ∈ H, inHigh x y z := by
    intro z hz
    exact hh z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
  have hbnd := interval_cover C H u v a b x y hu huv hv ha hab hb hx hxy hy hc' hh' hcover
  have hp := set_card_partition B hB ht hs
  change B.card = 1 + C.card + H.card at hp
  exact budget B.card C.card H.card (y-x) (v-u+1) (b-a+1) hp (by omega) (by omega) hbnd


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Any maximal terminal set obeys the interval-cover budget. The supplied
    high interval can be any enclosure, so its width need not be minimal. -/
theorem maximal_cover_strip (B : Finset ℕ) (u v a b x y : ℕ)
    (hB : ∀ z ∈ B, 1 ≤ z ∧ z ≤ 546) (ht : 546 ∈ B) (hs : SF B)
    (hmax : ∀ z : ℕ, 1 ≤ z → z ≤ 546 → z ∉ B → ¬ SF (insert z B))
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 135)
    (ha : 136 ≤ a) (hab : a ≤ b) (hb : b ≤ 272)
    (hx : 274 ≤ x) (hxy : x ≤ y) (hy : y ≤ 545)
    (hstrip : y ≤ 273+u ∨ 546 ≤ x+u)
    (hc : ∀ z ∈ B, z ≤ 272 → inLow u v a b z)
    (hh : ∀ z ∈ B, 274 ≤ z → z ≤ 545 → inHigh x y z) :
    275 ≤ B.card + 2*(y-x) + 2*(v-u+1) + 4*(b-a+1) := by
  let C := B.filter (· ≤ 272)
  let H := B.filter (fun z => 274 ≤ z ∧ z ≤ 545)
  have hmid : 273 ∉ B := by
    intro hm
    exact hs 273 hm 273 hm (by simpa using ht)
  have heq : B = insert 546 (C ∪ H) := by
    ext z
    constructor
    · intro hz
      have hbounds := hB z hz
      by_cases he : z = 546
      · exact mem_insert.mpr (Or.inl he)
      by_cases hl : z ≤ 272
      · exact mem_insert.mpr (Or.inr (mem_union_left _ (mem_filter.mpr ⟨hz,hl⟩)))
      have hne : z ≠ 273 := by intro he; subst z; exact hmid hz
      exact mem_insert.mpr (Or.inr (mem_union_right _ (mem_filter.mpr ⟨hz,by omega⟩)))
    · intro hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ht
      · rcases mem_union.mp hz with hz | hz <;> exact (mem_filter.mp hz).1
  have hcover : ∀ z ∈ Icc 274 545 \ H,
      (∃ p ∈ insert 546 (C ∪ H), ∃ q ∈ insert 546 (C ∪ H), p+q=z) ∨
      (∃ p ∈ insert 546 (C ∪ H), ∃ q ∈ insert 546 (C ∪ H), p+z=q) := by
    intro z hz
    have hzi := mem_Icc.mp (mem_sdiff.mp hz).1
    have hnot : z ∉ B := by
      intro hzB
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzB,hzi⟩)
    have hi := hmax z (by omega) (by omega) hnot
    rcases insertion_obstruction (fun x hx => (hB x hx).1) hs (show 1 ≤ z by omega) hi with
      ⟨p,hp,q,hq,he⟩ | ⟨p,hp,q,hq,he⟩ | hd
    · exact Or.inl ⟨p,heq ▸ hp,q,heq ▸ hq,he⟩
    · exact Or.inr ⟨p,heq ▸ hp,q,heq ▸ hq,he⟩
    · have := (hB (2*z) hd).2
      omega
  have hc' : ∀ z ∈ C, inLow u v a b z := by
    intro z hz
    exact hc z (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have hh' : ∀ z ∈ H, inHigh x y z := by
    intro z hz
    exact hh z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
  have hbnd := interval_cover_strip C H u v a b x y hu huv hv ha hab hb hx hxy hy hc' hh' hstrip hcover
  have hp := set_card_partition B hB ht hs
  change B.card = 1 + C.card + H.card at hp
  exact strip_budget B.card C.card H.card (y-x) (v-u+1) (b-a+1) hp (by omega) (by omega) hbnd


end IntervalMaximal

end ClassicalSchur.TerminalIntervalCollision546
