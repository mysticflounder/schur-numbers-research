/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalCapacity546

/-!
# Interval capacity for terminal saturation

For a target set D of sites, count possible blockers from each source bucket.
The bound is an upper bound on the number of distinct covered sites, so
collisions between candidate blockers do not invalidate it.
-/

namespace ClassicalSchur.TerminalSaturation546
open Finset

structure Bucket where
  lo : Nat
  hi : Nat
  members : Finset Nat
  bounded : ∀ x ∈ members, lo ≤ x ∧ x ≤ hi

/-- Capacity n contributes only if the possible output interval meets D. -/
def gate (D : Finset Nat) (l u n : Nat) : Nat :=
  if (D.filter fun x => l ≤ x ∧ x ≤ u).Nonempty then n else 0

private theorem gate_card (D S : Finset Nat) (l u n : Nat)
    (hn : S.card ≤ n) (hr : ∀ x ∈ S, l ≤ x ∧ x ≤ u) :
    (D ∩ S).card ≤ gate D l u n := by
  classical
  unfold gate
  split
  · exact (card_le_card inter_subset_right).trans hn
  · rename_i h
    have he : D ∩ S = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨x,hx⟩
      obtain ⟨hd,hs⟩ := mem_inter.mp hx
      exact h ⟨x,mem_filter.mpr ⟨hd,hr x hs⟩⟩
    simp [he]

def halves (A : Finset Nat) : Finset Nat :=
  (A.filter fun x => x % 2 = 0).image (· / 2)

def crossSums (A B : Finset Nat) : Finset Nat :=
  (A ×ˢ B).image fun q => q.1+q.2

def crossGaps (A B : Finset Nat) : Finset Nat :=
  ((A ×ˢ B).image fun q => gap q.1 q.2).erase 0

def localCover (D : Finset Nat) (b : Bucket) : Finset Nat :=
  (((D ∩ b.members) ∪ (D ∩ halves b.members)) ∪
    (D ∩ sums b.members)) ∪ (D ∩ gaps b.members)

def localCap (D : Finset Nat) (b : Bucket) : Nat :=
  let n := b.members.card
  gate D b.lo b.hi n +
  gate D ((b.lo+1)/2) (b.hi/2) n +
  gate D (2*b.lo) (2*b.hi) (n*(n+1)/2) +
  gate D 1 (b.hi-b.lo) (n*(n-1)/2)

def crossCover (D : Finset Nat) (a b : Bucket) : Finset Nat :=
  (D ∩ crossSums a.members b.members) ∪ (D ∩ crossGaps a.members b.members)

def crossCap (D : Finset Nat) (a b : Bucket) : Nat :=
  let n := a.members.card * b.members.card
  gate D (a.lo+b.lo) (a.hi+b.hi) n +
  gate D (max 1 (max (b.lo-a.hi) (a.lo-b.hi)))
    (max (b.hi-a.lo) (a.hi-b.lo)) n

private theorem local_card (D : Finset Nat) (b : Bucket) :
    (localCover D b).card ≤ localCap D b := by
  have hA := gate_card D b.members b.lo b.hi b.members.card le_rfl b.bounded
  have hh : (halves b.members).card ≤ b.members.card :=
    card_image_le.trans (card_le_card (filter_subset _ _))
  have hH := gate_card D (halves b.members) ((b.lo+1)/2) (b.hi/2)
    b.members.card hh (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hm,he⟩ := mem_filter.mp hx
      have := b.bounded x hm
      omega)
  have hS := gate_card D (sums b.members) (2*b.lo) (2*b.hi)
    (b.members.card*(b.members.card+1)/2) (by
      have := sums_card b.members
      omega) (by
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have := b.bounded x hx
      have := b.bounded y hy
      omega)
  have hG := gate_card D (gaps b.members) 1 (b.hi-b.lo)
    (b.members.card*(b.members.card-1)/2) (by
      have := gaps_card b.members
      omega) (by
      intro z hz
      obtain ⟨hn,hm⟩ := mem_erase.mp hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hm
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have := b.bounded x hx
      have := b.bounded y hy
      unfold gap at *
      omega)
  have h1 := card_union_le (D ∩ b.members) (D ∩ halves b.members)
  have h2 := card_union_le ((D ∩ b.members) ∪ (D ∩ halves b.members)) (D ∩ sums b.members)
  have h3 := card_union_le (((D ∩ b.members) ∪ (D ∩ halves b.members)) ∪
    (D ∩ sums b.members)) (D ∩ gaps b.members)
  simp only [localCover, localCap]
  omega

private theorem cross_card (D : Finset Nat) (a b : Bucket) :
    (crossCover D a b).card ≤ crossCap D a b := by
  have hS := gate_card D (crossSums a.members b.members) (a.lo+b.lo) (a.hi+b.hi)
    (a.members.card*b.members.card) (by
      unfold crossSums
      exact card_image_le.trans_eq (card_product _ _)) (by
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have := a.bounded x hx
      have := b.bounded y hy
      omega)
  have hG := gate_card D (crossGaps a.members b.members)
    (max 1 (max (b.lo-a.hi) (a.lo-b.hi)))
    (max (b.hi-a.lo) (a.hi-b.lo))
    (a.members.card*b.members.card) (by
      unfold crossGaps
      exact (card_le_card (erase_subset _ _)).trans
        (card_image_le.trans_eq (card_product _ _))) (by
      intro z hz
      obtain ⟨hn,hm⟩ := mem_erase.mp hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hm
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have := a.bounded x hx
      have := b.bounded y hy
      unfold gap at *
      omega)
  have h := card_union_le (D ∩ crossSums a.members b.members)
    (D ∩ crossGaps a.members b.members)
  simp only [crossCover, crossCap]
  omega

def crossAll (D : Finset Nat) (a : Bucket) : List Bucket → Finset Nat
  | [] => ∅
  | b :: bs => crossCover D a b ∪ crossAll D a bs

def crossAllCap (D : Finset Nat) (a : Bucket) : List Bucket → Nat
  | [] => 0
  | b :: bs => crossCap D a b + crossAllCap D a bs

def cover (D : Finset Nat) : List Bucket → Finset Nat
  | [] => ∅
  | b :: bs => (localCover D b ∪ crossAll D b bs) ∪ cover D bs

def capacity (D : Finset Nat) : List Bucket → Nat
  | [] => 0
  | b :: bs => localCap D b + crossAllCap D b bs + capacity D bs

private theorem crossAll_card (D : Finset Nat) (a : Bucket) (bs : List Bucket) :
    (crossAll D a bs).card ≤ crossAllCap D a bs := by
  induction bs with
  | nil => simp [crossAll,crossAllCap]
  | cons b bs ih =>
    simp only [crossAll,crossAllCap]
    exact (card_union_le _ _).trans (Nat.add_le_add (cross_card D a b) ih)

theorem cover_card (D : Finset Nat) (bs : List Bucket) :
    (cover D bs).card ≤ capacity D bs := by
  induction bs with
  | nil => simp [cover,capacity]
  | cons b bs ih =>
    simp only [cover,capacity]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (local_card D b)
        (crossAll_card D b bs))) ih)

private theorem crossAll_has {D : Finset Nat} {a b : Bucket} {bs : List Bucket}
    {z : Nat} (hb : b ∈ bs) (hz : z ∈ crossCover D a b) :
    z ∈ crossAll D a bs := by
  induction bs with
  | nil => simp at hb
  | cons q qs ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact mem_union_left _ hz
    · exact mem_union_right _ (ih h)

private theorem cover_local {D : Finset Nat} {b : Bucket} {bs : List Bucket}
    {z : Nat} (hb : b ∈ bs) (hz : z ∈ localCover D b) :
    z ∈ cover D bs := by
  induction bs with
  | nil => simp at hb
  | cons q qs ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact mem_union_left _ (mem_union_left _ hz)
    · exact mem_union_right _ (ih h)

private theorem crossCover_comm (D : Finset Nat) (a b : Bucket) :
    crossCover D a b = crossCover D b a := by
  have hs : crossSums a.members b.members = crossSums b.members a.members := by
    ext z
    constructor <;> intro h
    all_goals
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hm
      exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,Nat.add_comm _ _⟩
  have hg : crossGaps a.members b.members = crossGaps b.members a.members := by
    ext z
    constructor <;> intro h
    all_goals
      obtain ⟨hn,hm⟩ := mem_erase.mp h
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hm
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      exact mem_erase.mpr ⟨hn,mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,
        by simp [gap,max_comm,min_comm]⟩⟩
  simp [crossCover,hs,hg]

private theorem cover_cross {D : Finset Nat} {a b : Bucket} {bs : List Bucket}
    {z : Nat} (ha : a ∈ bs) (hb : b ∈ bs) (hn : a ≠ b)
    (hz : z ∈ crossCover D a b) : z ∈ cover D bs := by
  induction bs with
  | nil => simp at ha
  | cons q qs ih =>
    rcases List.mem_cons.mp ha with he | ha
    · subst q
      have hb' : b ∈ qs := (List.mem_cons.mp hb).resolve_left (Ne.symm hn)
      exact mem_union_left _ (mem_union_right _ (crossAll_has hb' hz))
    · rcases List.mem_cons.mp hb with he | hb
      · subst q
        rw [crossCover_comm] at hz
        have ha' : a ∈ qs := (List.mem_cons.mp ha).resolve_left hn
        exact mem_union_left _ (mem_union_right _ (crossAll_has ha' hz))
      · exact mem_union_right _ (ih ha hb)

/-- The interval capacity applies to every bucket cover of the terminal
class, even if some terminal sites are placed in more than one bucket.
The target set is restricted to positive sites through 546. -/
theorem interval_capacity {c : Word} (hs : Saturated c) (D : Finset Nat)
    (hD : D ⊆ Icc 1 546) (bs : List Bucket)
    (hbs : ∀ x ∈ sites c (c 546), ∃ b ∈ bs, x ∈ b.members) :
    D.card ≤ capacity D bs := by
  classical
  have hsub : D ⊆ cover D bs := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hD hz)
    rcases hs z h1 h2 with hc | hb
    · obtain ⟨b,hb,hm⟩ := hbs z (mem_sites.mpr ⟨h1,h2,hc⟩)
      apply cover_local hb
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz,hm⟩)))
    rcases hb with ⟨x,hx,y,hy,he⟩ | ⟨x,hx,y,hy,he⟩ | hb
    · obtain ⟨a,ha,hxa⟩ := hbs x hx
      obtain ⟨b,hb,hyb⟩ := hbs y hy
      by_cases hab : a = b
      · subst b
        apply cover_local ha
        exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
          ⟨hz,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hxa,hyb⟩,he⟩⟩))
      · apply cover_cross ha hb hab
        exact mem_union_left _ (mem_inter.mpr
          ⟨hz,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hxa,hyb⟩,he⟩⟩)
    · obtain ⟨a,ha,hxa⟩ := hbs x hx
      obtain ⟨b,hb,hyb⟩ := hbs y hy
      have he' : gap x y = z := by unfold gap; omega
      by_cases hab : a = b
      · subst b
        apply cover_local ha
        exact mem_union_right _ (mem_inter.mpr ⟨hz,mem_erase.mpr
          ⟨by omega,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hxa,hyb⟩,he'⟩⟩⟩)
      · apply cover_cross ha hb hab
        exact mem_union_right _ (mem_inter.mpr ⟨hz,mem_erase.mpr
          ⟨by omega,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hxa,hyb⟩,he'⟩⟩⟩)
    · obtain ⟨b,hb,hm⟩ := hbs (2*z) hb
      apply cover_local hb
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr
        ⟨hz,mem_image.mpr ⟨2*z,mem_filter.mpr ⟨hm,by omega⟩,by omega⟩⟩)))
  exact (card_le_card hsub).trans (cover_card D bs)

/-- Source buckets for the nested 4-, 8-, and 16-interval census. -/
def intervalBucket (A : Finset Nat) (l u : Nat) : Bucket :=
  ⟨l,u,A.filter (fun x => l ≤ x ∧ x ≤ u),fun x hx => (mem_filter.mp hx).2⟩

def intervalBuckets (A : Finset Nat) (m : Nat) : List Bucket :=
  ((List.range m).map fun i =>
    intervalBucket A (1+545*i/m) (545*(i+1)/m)) ++ [intervalBucket A 546 546]

/-- Every terminal site occurs in one of the concrete census buckets. -/
theorem intervalBuckets_cover (c : Word) {m : Nat}
    (hm : m = 4 ∨ m = 8 ∨ m = 16) :
    ∀ x ∈ sites c (c 546),
      ∃ b ∈ intervalBuckets (sites c (c 546)) m, x ∈ b.members := by
  intro x hx
  obtain ⟨h1,h2,_⟩ := mem_sites.mp hx
  by_cases he : x = 546
  · subst x
    refine ⟨intervalBucket (sites c (c 546)) 546 546,?_,?_⟩
    · simp [intervalBuckets]
    · exact mem_filter.mpr ⟨hx,by decide⟩
  let i := (m*x-1)/545
  have hi : i < m := by
    rcases hm with rfl | rfl | rfl <;> dsimp [i] <;> omega
  have hl : 1+545*i/m ≤ x := by
    rcases hm with rfl | rfl | rfl <;> dsimp [i] <;> omega
  have hu : x ≤ 545*(i+1)/m := by
    rcases hm with rfl | rfl | rfl <;> dsimp [i] <;> omega
  refine ⟨intervalBucket (sites c (c 546)) (1+545*i/m) (545*(i+1)/m),?_,?_⟩
  · apply List.mem_append.mpr
    exact Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · exact mem_filter.mpr ⟨hx,hl,hu⟩

/-- Every actual terminal histogram at a census granularity satisfies every
target-set capacity inequality. No numerical enumeration is used here. -/
theorem concrete_interval_capacity {c : Word} (hs : Saturated c)
    (D : Finset Nat) (hD : D ⊆ Icc 1 546) {m : Nat}
    (hm : m = 4 ∨ m = 8 ∨ m = 16) :
    D.card ≤ capacity D (intervalBuckets (sites c (c 546)) m) :=
  interval_capacity hs D hD _ (intervalBuckets_cover c hm)

/-- The population of a single source interval. -/
def binCount (A : Finset Nat) (m i : Nat) : Nat :=
  (intervalBucket A (1+545*i/m) (545*(i+1)/m)).members.card

def counts (A : Finset Nat) (m : Nat) : List Nat :=
  (List.range m).map (binCount A m)

@[simp] theorem counts_length (A : Finset Nat) (m : Nat) :
    (counts A m).length = m := by simp [counts]

/-- Cardinal additivity for adjacent intervals, including empty intervals. -/
private theorem adjacent_card (A : Finset Nat) (l t u : Nat)
    (ht : l ≤ t+1) (hu : t ≤ u) :
    (A.filter (fun x => l ≤ x ∧ x ≤ t)).card +
      (A.filter (fun x => t+1 ≤ x ∧ x ≤ u)).card =
      (A.filter (fun x => l ≤ x ∧ x ≤ u)).card := by
  let P := A.filter (fun x => l ≤ x ∧ x ≤ t)
  let Q := A.filter (fun x => t+1 ≤ x ∧ x ≤ u)
  have hd : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x hx hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have he : P ∪ Q = A.filter (fun x => l ≤ x ∧ x ≤ u) := by
    ext x
    simp only [P,Q,mem_union,mem_filter]
    constructor
    · rintro (h | h) <;> exact ⟨h.1,by omega⟩
    · intro h
      by_cases hx : x ≤ t
      · exact Or.inl ⟨h.1,by omega⟩
      · exact Or.inr ⟨h.1,by omega⟩
  change P.card + Q.card = _
  rw [← card_union_of_disjoint hd,he]

private theorem prefix_count (A : Finset Nat) {m : Nat}
    (hm : m = 4 ∨ m = 8 ∨ m = 16) (k : Nat) :
    ((List.range k).map (binCount A m)).sum =
      (A.filter (fun x => 1 ≤ x ∧ x ≤ 545*k/m)).card := by
  induction k with
  | zero =>
    simp
    symm
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro x _ hx
    omega
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    unfold binCount intervalBucket
    have hm' : 545*k/m ≤ 545*(k+1)/m :=
      Nat.div_le_div_right (by omega)
    simpa only [Nat.add_comm 1] using adjacent_card A 1 (545*k/m) (545*(k+1)/m)
      (Nat.succ_le_succ (Nat.zero_le _)) hm'

/-- The profile below 546 has total one less than the terminal population. -/
theorem counts_sum (c : Word) {m : Nat} (hm : m = 4 ∨ m = 8 ∨ m = 16) :
    (counts (sites c (c 546)) m).sum = (sites c (c 546)).card - 1 := by
  let A := sites c (c 546)
  have ht : 546 ∈ A := mem_sites.mpr ⟨by decide,by decide,rfl⟩
  unfold counts
  rw [prefix_count _ hm]
  have he : 545*m/m = 545 := by
    rcases hm with rfl | rfl | rfl <;> decide
  rw [he]
  have hf : A.filter (fun x => 1 ≤ x ∧ x ≤ 545) = A.erase 546 := by
    ext x
    simp only [mem_filter,mem_erase]
    constructor
    · intro h
      exact ⟨by omega,h.1⟩
    · intro h
      have := (mem_sites.mp h.2).1
      have := (mem_sites.mp h.2).2.1
      exact ⟨h.2,by omega⟩
  change (A.filter (fun x => 1 ≤ x ∧ x ≤ 545)).card = A.card - 1
  rw [hf,card_erase_of_mem ht]

/-- Refinement preserves coverage: a coarse count is the sum of its two
child counts at twice the granularity. -/
theorem binCount_refine (A : Finset Nat) {m : Nat} (hm : m = 4 ∨ m = 8)
    (i : Nat) :
    binCount A m i = binCount A (2*m) (2*i) + binCount A (2*m) (2*i+1) := by
  have hl : 545*(2*i)/(2*m) = 545*i/m := by
    rcases hm with rfl | rfl <;> omega
  have hu : 545*(2*i+1+1)/(2*m) = 545*(i+1)/m := by
    rcases hm with rfl | rfl <;> omega
  have hlt : 545*i/m ≤ 545*(2*i+1)/(2*m) := by
    rcases hm with rfl | rfl <;> omega
  have htu : 545*(2*i+1)/(2*m) ≤ 545*(i+1)/m := by
    rcases hm with rfl | rfl <;> omega
  unfold binCount intervalBucket
  rw [hl,hu]
  simpa only [Nat.add_comm 1] using (adjacent_card A (1+545*i/m) (545*(2*i+1)/(2*m))
    (545*(i+1)/m) (by omega) htu).symm

end ClassicalSchur.TerminalSaturation546
