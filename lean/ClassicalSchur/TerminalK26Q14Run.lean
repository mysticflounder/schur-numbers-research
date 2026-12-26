/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Q14Check
import ClassicalSchur.Terminal710Fits

namespace ClassicalSchur.TerminalK26Q14
open ClassicalSchur.Terminal710

private theorem force_eq {β : Type} (n : Nat) (k : Nat → β) : force n k = k n := by
  induction n with
  | zero => rfl
  | succ n _ => simp [force]

private theorem forceCells_eq {β : Type} (s : List Cell) (k : List Cell → β) :
    forceCells s k = k s := by
  induction s generalizing k with
  | nil => rfl
  | cons c s ih =>
      cases c with
      | mk a b n =>
          change force a (fun a => force b (fun b => force n
            (fun n => forceCells s (fun t => k (⟨a, b, n⟩ :: t))))) =
            k (⟨a, b, n⟩ :: s)
          rw [force_eq, force_eq, force_eq]
          exact ih _

def Live (A : Finset Nat) (st : Stack) : Prop :=
  ∃ L ∈ st, Fits L A

private theorem eqCells_spec : ∀ s t : List Cell, eqCells s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [eqCells, Bool.and_eq_true] at h
      obtain ⟨ha, hb, hn, hs⟩ := h
      have hab : a = b := by
        cases a
        cases b
        simp only [Cell.mk.injEq]
        exact ⟨Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hb,
          Nat.eq_of_beq_eq_true hn⟩
      simp [hab, eqCells_spec s t hs]
  | [], _ :: _, h => by simp [eqCells] at h
  | _ :: _, [], h => by simp [eqCells] at h

theorem eqStack_spec : ∀ s t : Stack, eqStack s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [eqStack, Bool.and_eq_true] at h
      obtain ⟨ha, hs⟩ := h
      exact congrArg₂ List.cons (eqCells_spec a b ha) (eqStack_spec s t hs)
  | [], _ :: _, h => by simp [eqStack] at h
  | _ :: _, [], h => by simp [eqStack] at h

theorem step_sound {A : Finset Nat} {db x : Nat} {s : List Cell} {rest : Stack}
    (hsplit : ∀ {pre suf : List Cell} {c : Cell},
      Fits (pre ++ c :: suf) A → maySplit c = true →
        ∃ u ∈ children pre suf c, Fits u A)
    (hkill : ∀ (i : Nat), i < 2048 → ∀ (L : List Cell), Fits L A →
      kill (entry db i) L = false)
    (hx : x < 2048) (h : Live A (s :: rest)) : Live A (step db x s rest) := by
  rcases h with ⟨L, hmem, hfit⟩
  rcases List.mem_cons.mp hmem with htop | hrest
  · subst L
    by_cases hbig : 32 ≤ x
    · have hble : Nat.ble 32 x = true := by
        exact Nat.ble_eq.mpr hbig
      by_cases hk : kill (entry db (x - 32)) s = true
      · have hi : x - 32 < 2048 := by omega
        have hf := hkill (x - 32) hi s hfit
        rw [hk] at hf
        contradiction
      · refine ⟨s, ?_, hfit⟩
        simp [step, hble, hk]
    · have hsmall : x < 32 := by omega
      have hble : Nat.ble 32 x = false := by
        apply Bool.eq_false_iff.mpr
        intro hb
        exact (Nat.not_le.mpr hsmall) (Nat.ble_eq.mp hb)
      cases hdrop : s.drop x with
      | nil =>
          refine ⟨s, ?_, hfit⟩
          simp [step, hble, hdrop]
      | cons c suf =>
          by_cases hs : maySplit c = true
          · have hfit' : Fits (s.take x ++ c :: suf) A := by
              have htmp := hfit
              rw [← List.take_append_drop x s, hdrop] at htmp
              exact htmp
            obtain ⟨u, hu, hufit⟩ := hsplit hfit' hs
            have hstep : step db x s rest = children (List.take x s) suf c ++ rest := by
              simp [step, hble, hdrop, hs]
            rw [hstep]
            exact ⟨u, List.mem_append_left rest hu, hufit⟩
          · refine ⟨s, ?_, hfit⟩
            simp [step, hble, hdrop, hs]
  · have htail : Live A rest := ⟨L, hrest, hfit⟩
    by_cases hbig : 32 ≤ x
    · have hble : Nat.ble 32 x = true := by
        exact Nat.ble_eq.mpr hbig
      by_cases hk : kill (entry db (x - 32)) s = true
      · simpa [step, hble, hk] using htail
      · have hnew : ∃ L ∈ s :: rest, Fits L A := by
          exact ⟨L, List.mem_cons_of_mem _ hrest, hfit⟩
        simp [step, hble, hk]
        exact hnew
    · have hsmall : x < 32 := by omega
      have hble : Nat.ble 32 x = false := by
        apply Bool.eq_false_iff.mpr
        intro hb
        exact (Nat.not_le.mpr hsmall) (Nat.ble_eq.mp hb)
      cases hdrop : s.drop x with
      | nil =>
          have hnew : ∃ L ∈ s :: rest, Fits L A := by
            exact ⟨L, List.mem_cons_of_mem _ hrest, hfit⟩
          simp only [step, hble, hdrop]
          simpa [Live] using hnew
      | cons c suf =>
          by_cases hs : maySplit c = true
          · rcases htail with ⟨L', hL', hfit'⟩
            have hstep : step db x s rest = children (List.take x s) suf c ++ rest := by
              simp [step, hble, hdrop, hs]
            rw [hstep]
            exact ⟨L', List.mem_append_right _ hL', hfit'⟩
          · have hnew : ∃ L ∈ s :: rest, Fits L A := by
              exact ⟨L, List.mem_cons_of_mem _ hrest, hfit⟩
            simp only [step, hble, hdrop, hs]
            simpa [Live] using hnew

theorem run_sound {A : Finset Nat} {db fuel : Nat}
    (hsplit : ∀ {pre suf : List Cell} {c : Cell},
      Fits (pre ++ c :: suf) A → maySplit c = true →
        ∃ u ∈ children pre suf c, Fits u A)
    (hkill : ∀ (i : Nat), i < 2048 → ∀ (L : List Cell), Fits L A →
      kill (entry db i) L = false) :
    ∀ (tokens : Nat) (st : Stack), Live A st → Live A (run db fuel tokens st) := by
  induction fuel with
  | zero => intro tokens st h; exact h
  | succ fuel ih =>
      intro tokens st h
      cases st with
      | nil => rcases h with ⟨L, hL, _⟩; simp at hL
      | cons s rest =>
          have hr : run db (fuel + 1) tokens (s :: rest) =
              run db fuel (Nat.shiftRight tokens 11) (step db (Nat.mod tokens 2048) s rest) := by
            simp [run, forceCells_eq, force_eq]
          rw [hr]
          exact ih (Nat.shiftRight tokens 11) _
            (step_sound hsplit hkill (Nat.mod_lt tokens (by decide)) h)

theorem shard_sound {A : Finset Nat} {db fuel tokens : Nat} {s t : Stack}
    (hsplit : ∀ {pre suf : List Cell} {c : Cell},
      Fits (pre ++ c :: suf) A → maySplit c = true →
        ∃ u ∈ children pre suf c, Fits u A)
    (hkill : ∀ (i : Nat), i < 2048 → ∀ (L : List Cell), Fits L A →
      kill (entry db i) L = false)
    (h : shard db fuel tokens s t = true)
    (hs : ∃ L ∈ s, Fits L A) : ∃ L ∈ t, Fits L A := by
  have hr := run_sound (fuel := fuel) hsplit hkill tokens s hs
  have heq : run db fuel tokens s = t := eqStack_spec _ _ h
  rw [← heq]
  exact hr

end ClassicalSchur.TerminalK26Q14
