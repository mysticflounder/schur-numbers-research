/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalCoverCheck546
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# Soundness of the checker for four distances

If the tokens empty the stack, then every admissible multiset of entries that fits the starting
state lies inside a mask of the table.
-/

namespace ClassicalSchur.TerminalCoverSound546
open TerminalCoverCheck546
open TerminalChecker546 (force forceList lane eqList)

@[simp] private theorem force_eq {β : Type} (n : ℕ) (k : ℕ → β) : force n k = k n := by
  cases n <;> rfl

@[simp] private theorem forceList_eq {β : Type} (L : List ℕ) :
    ∀ k : List ℕ → β, forceList L k = k L := by
  induction L with
  | nil => intro k; rfl
  | cons a t ih =>
    intro k
    change force a (fun a => forceList t fun t => k (a :: t)) = _
    rw [force_eq, ih]

/-- The entries of `D` can be distributed over the cells. -/
def Fits : List ℕ → Multiset ℕ → Prop
  | [], D => D = 0
  | c :: t, D => c % 8 ≠ 0 ∧ ∃ P Q, D = P + Q ∧ Multiset.card P = c % 8 ∧
      (∀ x ∈ P, (c / 8).testBit x = true) ∧ Fits t Q

/-- No sum of two entries below 272 is an entry below 272. -/
def Free (D : Multiset ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, 1 ≤ x → 1 ≤ y → z ≤ 271 → x + y ≠ z

/-- No mask of the table contains all entries. -/
def Missed (T : ℕ) (D : Multiset ℕ) : Prop := ∀ i, ∃ x ∈ D, (lane T 273 i).testBit x = false

private theorem code {b n : ℕ} (h : n < 8) : (8 * b + n) % 8 = n ∧ (8 * b + n) / 8 = b := by omega

private theorem fits_cons {b n : ℕ} {t : List ℕ} {P Q : Multiset ℕ} (h0 : n ≠ 0) (h8 : n < 8)
    (hP : Multiset.card P = n) (hb : ∀ x ∈ P, b.testBit x = true) (hQ : Fits t Q) :
    Fits ((8 * b + n) :: t) (P + Q) := by
  refine ⟨by rwa [(code h8).1], P, Q, rfl, by rw [(code h8).1, hP], ?_, hQ⟩
  rwa [(code h8).2]

private theorem kids_cons (g c : ℕ) (t : List ℕ) (put : List ℕ → List ℕ)
    (rest : List (List ℕ)) : kids g (c :: t) put rest =
      bif Nat.beq (c / 8 &&& g) 0 then
        put ((8 * (c / 8 ^^^ (c / 8 &&& g)) + c % 8) :: t) :: rest
      else bif Nat.beq (c / 8 ^^^ (c / 8 &&& g)) 0 then
        kids g t (fun s => put ((8 * (c / 8 &&& g) + c % 8) :: s)) rest
      else ((List.range (c % 8 - 1)).map fun j =>
          put ((8 * (c / 8 &&& g) + (c % 8 - (j + 1))) ::
            (8 * (c / 8 ^^^ (c / 8 &&& g)) + (j + 1)) :: t)) ++
        (put ((8 * (c / 8 ^^^ (c / 8 &&& g)) + c % 8) :: t) ::
          kids g t (fun s => put ((8 * (c / 8 &&& g) + c % 8) :: s)) rest) := by
  change force (c / 8) (fun b => force (c % 8) fun n => force (b &&& g) fun i =>
    force (b ^^^ i) fun o => bif Nat.beq i 0 then put ((8 * o + n) :: t) :: rest
      else bif Nat.beq o 0 then kids g t (fun s => put ((8 * i + n) :: s)) rest
      else ((List.range (n - 1)).map fun j =>
          put ((8 * i + (n - (j + 1))) :: (8 * o + (j + 1)) :: t)) ++
        (put ((8 * o + n) :: t) :: kids g t (fun s => put ((8 * i + n) :: s)) rest)) = _
  rw [force_eq, force_eq, force_eq, force_eq]

private theorem drop_cons (z c : ℕ) (t : List ℕ) (put : List ℕ → List ℕ)
    (rest : List (List ℕ)) : drop z (c :: t) put rest =
      bif Nat.beq (c / 8 ^^^ (c / 8 &&& z)) 0 then rest
      else drop z t (fun s => put ((8 * (c / 8 ^^^ (c / 8 &&& z)) + c % 8) :: s)) rest := by
  change force (c / 8) (fun b => force (b ^^^ (b &&& z)) fun o =>
    bif Nat.beq o 0 then rest else drop z t (fun s => put ((8 * o + c % 8) :: s)) rest) = _
  rw [force_eq, force_eq]

private theorem arcs_cons (F T c : ℕ) (t : List ℕ) (i : ℕ) : arcs F T (c :: t) i =
    ((Nat.ble (c / 65536) (c % 256) && Nat.ble (69 * (c % 256) + 1) (c / 65536 * F)) &&
      (Nat.beq (lane T 273 i) (arc (c % 256) (c / 256 % 256) (c / 65536)) &&
        arcs F T t (i + 1))) := by
  change force (c % 256) (fun m => force (c / 256 % 256) fun j => force (c / 65536) fun w =>
    ((Nat.ble w m && Nat.ble (69 * m + 1) (w * F)) && (Nat.beq (lane T 273 i) (arc m j w) &&
      force (i + 1) (arcs F T t)))) = _
  rw [force_eq, force_eq, force_eq, force_eq]

private theorem kids_rest (g : ℕ) (L : List ℕ) : ∀ (put : List ℕ → List ℕ) (rest : List (List ℕ))
    (s : List ℕ), s ∈ rest → s ∈ kids g L put rest := by
  induction L with
  | nil => intro put rest s h; exact h
  | cons c t ih =>
    intro put rest s h
    rw [kids_cons]
    cases Nat.beq (c / 8 &&& g) 0
    · cases Nat.beq (c / 8 ^^^ (c / 8 &&& g)) 0
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ih _ rest s h))
      · exact ih _ rest s h
    · exact List.mem_cons_of_mem _ h

private theorem kids_split (g : ℕ) (L : List ℕ) : ∀ (put : List ℕ → List ℕ)
    (rest : List (List ℕ)) (Q R : Multiset ℕ), Fits L Q →
    (∀ s Q', Fits s Q' → Fits (put s) (R + Q')) → (∀ x ∈ R, g.testBit x = true) →
    (∃ x ∈ R + Q, g.testBit x = false) → ∃ s ∈ kids g L put rest, Fits s (R + Q) := by
  induction L with
  | nil =>
    intro put rest Q R hQ _ hR ⟨x, hx, hg⟩
    rw [show Q = 0 from hQ, add_zero] at hx
    rw [hR x hx] at hg
    exact absurd hg (by simp)
  | cons c t ih =>
    intro put rest Q R hQ hput hR hx
    obtain ⟨h0, P, Q', rfl, hP, hb, hQ'⟩ := hQ
    have h8 : c % 8 < 8 := Nat.mod_lt _ (by norm_num)
    set b := c / 8 with hbd
    set n := c % 8 with hn
    set I := P.filter fun x => g.testBit x = true
    set O := P.filter fun x => ¬ g.testBit x = true
    have hIO : I + O = P := Multiset.filter_add_not _ P
    have bitI : ∀ x ∈ I, (b &&& g).testBit x = true := fun x hx => by
      obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      rw [Nat.testBit_and, hb x h1, h2]; rfl
    have bitO : ∀ x ∈ O, (b ^^^ (b &&& g)).testBit x = true := fun x hx => by
      obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      rw [Nat.testBit_xor, Nat.testBit_and, hb x h1, Bool.eq_false_iff.mpr h2]; rfl
    have cards : Multiset.card I + Multiset.card O = n := by
      rw [← Multiset.card_add, hIO, hP]
    -- all entries of this cell are outside
    have allOut (h : Multiset.card I = 0) :
        Fits (put ((8 * (b ^^^ (b &&& g)) + n) :: t)) (R + (P + Q')) := by
      have hI := Multiset.card_eq_zero.mp h
      refine hput _ _ (fits_cons h0 h8 hP ?_ hQ')
      rw [← hIO, hI, zero_add]
      exact bitO
    -- all entries of this cell are inside
    have allIn (h : Multiset.card O = 0) : ∃ s ∈ kids g t
        (fun s => put ((8 * (b &&& g) + n) :: s)) rest, Fits s (R + (P + Q')) := by
      have hO := Multiset.card_eq_zero.mp h
      have hPI : ∀ x ∈ P, x ∈ I := by rw [← hIO, hO, add_zero]; exact fun _ h => h
      obtain ⟨s, hs, hf⟩ := ih (fun s => put ((8 * (b &&& g) + n) :: s)) rest Q' (R + P) hQ'
        (fun s Q'' hs => by
          rw [add_assoc]
          exact hput _ _ (fits_cons h0 h8 hP (fun x hx => bitI x (hPI x hx)) hs))
        (fun x hx => (Multiset.mem_add.mp hx).elim (hR x)
          fun hx => (Multiset.mem_filter.mp (hPI x hx)).2)
        (by rwa [add_assoc])
      exact ⟨s, hs, by rwa [add_assoc] at hf⟩
    have zero {a : ℕ} {A : Multiset ℕ} (h : Nat.beq a 0 = true)
        (hA : ∀ x ∈ A, a.testBit x = true) : Multiset.card A = 0 := by
      rw [Multiset.card_eq_zero]
      refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
      have := hA x hx
      rw [Nat.eq_of_beq_eq_true h, Nat.zero_testBit] at this
      exact Bool.false_ne_true this
    rw [kids_cons]
    cases hi : Nat.beq (c / 8 &&& g) 0
    · cases ho : Nat.beq (c / 8 ^^^ (c / 8 &&& g)) 0
      · by_cases cO : Multiset.card O = 0
        · obtain ⟨s, hs, hf⟩ := allIn cO
          exact ⟨s, List.mem_append_right _ (List.mem_cons_of_mem _ hs), hf⟩
        by_cases cI : Multiset.card I = 0
        · exact ⟨_, List.mem_append_right _ List.mem_cons_self, allOut cI⟩
        refine ⟨put ((8 * (b &&& g) + (n - (Multiset.card O - 1 + 1))) ::
          (8 * (b ^^^ (b &&& g)) + (Multiset.card O - 1 + 1)) :: t), ?_, ?_⟩
        · refine List.mem_append_left _ (List.mem_map.mpr
            ⟨Multiset.card O - 1, List.mem_range.mpr ?_, rfl⟩)
          change _ < n - 1
          omega
        · refine hput _ _ ?_
          rw [← hIO, add_assoc]
          exact fits_cons (by omega) (by omega) (by omega) bitI
            (fits_cons (by omega) (by omega) (by omega) bitO hQ')
      · exact allIn (zero ho bitO)
    · exact ⟨_, List.mem_cons_self, allOut (zero hi bitI)⟩

private theorem pinned_mem {u : ℕ} : ∀ {L : List ℕ} {D : Multiset ℕ}, pinned u L = true →
    Fits L D → u ∈ D
  | [], _, h, _ => absurd h (by simp [pinned])
  | c :: t, D, h, hf => by
    obtain ⟨h0, P, Q, rfl, hP, hb, hQ⟩ := hf
    have h : cond (Nat.beq (c / 8) (2 ^ u)) true (pinned u t) = true := h
    cases hc : Nat.beq (c / 8) (2 ^ u) with
    | false =>
      rw [hc] at h
      exact Multiset.mem_add.mpr (Or.inr (pinned_mem h hQ))
    | true =>
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hP]; omega)
      have := hb x hx
      rw [Nat.eq_of_beq_eq_true hc, Nat.testBit_two_pow] at this
      exact Multiset.mem_add.mpr (Or.inl (of_decide_eq_true this ▸ hx))

set_option exponentiation.threshold 300 in
private theorem banned_out {u v x : ℕ} {D : Multiset ℕ} (hD : Free D) (hpos : ∀ x ∈ D, 1 ≤ x)
    (hu : u ∈ D) (hv : v ∈ D) (hu' : u ≤ 271) (hv' : v ≤ 271) (hx : x ∈ D) :
    (banned u v).testBit x = false := by
  rw [Bool.eq_false_iff]
  intro h
  have h : ((2 ^ 272 - 2) &&& ((2 ^ (u + v) ||| 2 ^ (u - v)) ||| (2 ^ (v - u) |||
    cond (Nat.beq u v) (cond (Nat.beq (u % 2) 0) (2 ^ (u / 2)) 0) 0))).testBit x = true := h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hx271 : x ≤ 271 := by
    by_contra hc
    have : 2 ^ 272 ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) this)] at h1
    exact Bool.false_ne_true h1
  have px := hpos x hx
  have pu := hpos u hu
  have pv := hpos v hv
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h2
  rcases h2 with (h | h) | h | h
  · exact hD u hu v hv x hx pu pv hx271 h
  · exact hD x hx v hv u hu px pv hu' (by omega)
  · exact hD x hx u hu v hv px pu hv' (by omega)
  · cases h1 : Nat.beq u v with
    | false => simp [h1] at h
    | true =>
      cases h2 : Nat.beq (u % 2) 0 with
      | false => simp [h1, h2] at h
      | true =>
        have := Nat.eq_of_beq_eq_true h2
        simp only [h1, h2, Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact hD x hx x hx u hu px px hu' (by omega)

private theorem drop_rest (z : ℕ) (L : List ℕ) : ∀ (put : List ℕ → List ℕ)
    (rest : List (List ℕ)) (s : List ℕ), s ∈ rest → s ∈ drop z L put rest := by
  induction L with
  | nil => intro put rest s h; exact List.mem_cons_of_mem _ h
  | cons c t ih =>
    intro put rest s h
    rw [drop_cons]
    cases Nat.beq (c / 8 ^^^ (c / 8 &&& z)) 0
    · exact ih _ rest s h
    · exact h

private theorem drop_split (z : ℕ) (L : List ℕ) : ∀ (put : List ℕ → List ℕ)
    (rest : List (List ℕ)) (Q R : Multiset ℕ), Fits L Q →
    (∀ s Q', Fits s Q' → Fits (put s) (R + Q')) → (∀ x ∈ Q, z.testBit x = false) →
    ∃ s ∈ drop z L put rest, Fits s (R + Q) := by
  induction L with
  | nil => intro put rest Q R hQ hput _; exact ⟨put [], List.mem_cons_self, hput _ _ hQ⟩
  | cons c t ih =>
    intro put rest Q R hQ hput hz
    obtain ⟨h0, P, Q', rfl, hP, hb, hQ'⟩ := hQ
    have h8 : c % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have bit : ∀ x ∈ P, (c / 8 ^^^ (c / 8 &&& z)).testBit x = true := fun x hx => by
      rw [Nat.testBit_xor, Nat.testBit_and, hb x hx, hz x (Multiset.mem_add.mpr (Or.inl hx))]
      rfl
    rw [drop_cons]
    cases ho : Nat.beq (c / 8 ^^^ (c / 8 &&& z)) 0
    · obtain ⟨s, hs, hf⟩ := ih
        (fun s => put ((8 * (c / 8 ^^^ (c / 8 &&& z)) + c % 8) :: s)) rest Q' (R + P) hQ'
        (fun s Q'' hs => by
          rw [add_assoc]
          exact hput _ _ (fits_cons h0 h8 hP bit hs))
        (fun x hx => hz x (Multiset.mem_add.mpr (Or.inr hx)))
      exact ⟨s, hs, by rwa [add_assoc] at hf⟩
    · obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hP]; omega)
      have h1 := bit x hx
      rw [show c / 8 ^^^ (c / 8 &&& z) = 0 from Nat.eq_of_beq_eq_true ho, Nat.zero_testBit] at h1
      exact absurd h1 (by simp)

/-- Some state of the stack describes `D`. -/
def Alive (D : Multiset ℕ) (st : List (List ℕ)) : Prop := ∃ s ∈ st, Fits s D

variable {T : ℕ} {D : Multiset ℕ}

theorem step_sound (hD : Free D) (hpos : ∀ x ∈ D, 1 ≤ x) (hT : Missed T D) {x : ℕ} {L : List ℕ}
    {rest : List (List ℕ)} (h : Alive D (L :: rest)) : Alive D (step T x L rest) := by
  have start : ∀ s Q', Fits s Q' → Fits ((fun s => s) s) (0 + Q') := fun s Q' h => by
    rwa [zero_add]
  unfold step
  simp only [force_eq]
  cases Nat.beq (Nat.mod x 4096) 4095
  · obtain ⟨s, hs, hf⟩ := h
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨s', h1, h2⟩ := kids_split (lane T 273 (x % 4096)) s (fun s => s) rest D 0 hf start
        (by simp) (by rw [zero_add]; exact hT _)
      exact ⟨s', h1, by rwa [zero_add] at h2⟩
    · exact ⟨s, kids_rest _ _ _ _ _ hs, hf⟩
  · set v := Nat.mod (Nat.div x 4096) 512
    set u := Nat.div (Nat.div x 4096) 512
    cases hc : ((Nat.ble u 271 && Nat.ble v 271) && (pinned u L && pinned v L)) with
    | false => exact h
    | true =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hu, hv⟩, pu, pv⟩ := hc
      obtain ⟨s, hs, hf⟩ := h
      rcases List.mem_cons.mp hs with rfl | hs
      · obtain ⟨s', h1, h2⟩ := drop_split (banned u v) s (fun s => s) rest D 0 hf start
          fun x hx => banned_out hD hpos (pinned_mem pu hf) (pinned_mem pv hf)
            (Nat.le_of_ble_eq_true hu) (Nat.le_of_ble_eq_true hv) hx
        exact ⟨s', h1, by rwa [zero_add] at h2⟩
      · exact ⟨s, drop_rest _ _ _ _ _ hs, hf⟩

theorem run_sound (hD : Free D) (hpos : ∀ x ∈ D, 1 ≤ x) (hT : Missed T D) (fuel : ℕ) :
    ∀ (t : ℕ) (st : List (List ℕ)), Alive D st → Alive D (run T fuel t st) := by
  induction fuel with
  | zero => intro t st h; exact h
  | succ n ih =>
    intro t st h
    cases st with
    | nil => obtain ⟨s, hs, _⟩ := h; simp at hs
    | cons s rest =>
      change Alive D (forceList s fun L => force (Nat.shiftRight t 32) fun t' =>
        run T n t' (step T (Nat.mod t 4294967296) L rest))
      simp only [forceList_eq, force_eq]
      exact ih _ _ (step_sound hD hpos hT h)

private theorem eqList_spec : ∀ s t : List ℕ, eqList s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    have h : (Nat.beq a b && eqList s t) = true := h
    rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqList_spec s t h.2]
  | [], _ :: _, h => by simp [eqList] at h
  | _ :: _, [], h => by simp [eqList] at h

private theorem eqStates_spec : ∀ s t : List (List ℕ), eqStates s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    have h : (eqList a b && eqStates s t) = true := h
    rw [Bool.and_eq_true] at h
    rw [eqList_spec a b h.1, eqStates_spec s t h.2]
  | [], _ :: _, h => by simp [eqStates] at h
  | _ :: _, [], h => by simp [eqStates] at h

theorem shard_sound (hD : Free D) (hpos : ∀ x ∈ D, 1 ≤ x) (hT : Missed T D) {fuel tokens : ℕ}
    {s t : List (List ℕ)} (h : shard T fuel tokens s t = true) (hs : Alive D s) : Alive D t :=
  eqStates_spec _ _ h ▸ run_sound hD hpos hT fuel tokens s hs

/-! ### The table -/

/-- Mask `i` contains only 272 and distances that a pattern with `w / m > 69 / F` allows. -/
def Arc (F T i : ℕ) : Prop := ∃ m j w, w ≤ m ∧ 69 * m < w * F ∧
  ∀ d, (lane T 273 i).testBit d = true → d ≤ 271 → w ≤ j * d % m ∧ j * d % m + w ≤ m

set_option exponentiation.threshold 300 in
private theorem arc_bit (m j w d : ℕ) (h : (arc m j w).testBit d = true) (hd : d ≤ 271) :
    w ≤ j * d % m ∧ j * d % m + w ≤ m := by
  have aux : ∀ n, (Nat.rec (motive := fun _ => ℕ) 0 (fun d ih =>
      force (Nat.mod (Nat.mul j d) m) fun r =>
        cond (and (Nat.ble w r) (Nat.ble (Nat.add r w) m)) (Nat.lor ih (Nat.pow 2 d)) ih)
        n : ℕ).testBit d = true → w ≤ j * d % m ∧ j * d % m + w ≤ m := by
    intro n
    induction n with
    | zero => intro h; simp at h
    | succ n ih =>
      intro h
      simp only [force_eq] at h ih
      cases hc : (Nat.ble w (Nat.mod (Nat.mul j n) m) &&
          Nat.ble (Nat.add (Nat.mod (Nat.mul j n) m) w) m) with
      | false => rw [hc] at h; exact ih h
      | true =>
        rw [hc] at h
        have h : (_ ||| 2 ^ n : ℕ).testBit d = true := h
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
        rcases h with h | rfl
        · exact ih h
        · rw [Bool.and_eq_true] at hc
          exact ⟨Nat.le_of_ble_eq_true hc.1, Nat.le_of_ble_eq_true hc.2⟩
  have h : (2 ^ 272 ||| _ : ℕ).testBit d = true := h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact aux 272 h

theorem arcs_sound {F T : ℕ} (L : List ℕ) : ∀ i, arcs F T L i = true →
    ∀ k < L.length, Arc F T (i + k) := by
  induction L with
  | nil => intro i _ k hk; simp at hk
  | cons c t ih =>
    intro i h k hk
    rw [arcs_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    cases k with
    | zero =>
      refine ⟨c % 256, c / 256 % 256, c / 65536, Nat.le_of_ble_eq_true h1,
        Nat.le_of_ble_eq_true h2, fun d hd hd' => arc_bit _ _ _ _ ?_ hd'⟩
      rwa [← Nat.eq_of_beq_eq_true h3]
    | succ k =>
      have := ih (i + 1) h4 k (by simpa using hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

end ClassicalSchur.TerminalCoverSound546
