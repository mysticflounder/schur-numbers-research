import ClassicalSchur.SingleMaskData545

/-!
# Uniqueness of a viable placement of the 420-site mask

Ten comparisons among seven sites pinned in every viable placement distinguish
the multipliers. Comparing colours for equality makes the observations
independent of the palette permutation. A second sample sees every colour,
which determines the permutation once the multiplier is known.
-/

namespace ClassicalSchur.Locked545.SingleMask

/-- Use the hole value for any out-of-range observation as well. -/
private def pin (u i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ 545 then (mask[u * i % 546 - 1]?).getD 6 else 6

private theorem read_pin {w : ℕ → Fin 6} {u i : ℕ} {π : Equiv.Perm (Fin 6)}
    (h : Matches w u π) (hi : pin u i < 6) : (π (w i)).val = pin u i := by
  unfold pin at hi ⊢
  split at hi <;> rename_i hb
  · rw [ite_eq_left hb]
    cases he : mask[u * i % 546 - 1]? with
    | none => simp [he] at hi
    | some c => exact h i c hb.1 hb.2 he (by simpa [he] using hi)
  · exact absurd hi (Nat.lt_irrefl _)

private def probes : List (ℕ × ℕ) :=
  [(91, 117), (39, 91), (182, 544), (20, 195), (20, 182),
   (20, 39), (20, 544), (20, 117), (117, 544), (195, 544)]

private def signature (f : ℕ → ℕ) : List Bool :=
  probes.map fun p => decide (f p.1 = f p.2)

private theorem probes_pinned :
    (viable.all fun u => probes.all fun p =>
      decide (pin u p.1 < 6 ∧ pin u p.2 < 6)) = true := by
  decide +kernel

private theorem separates :
    (viable.all fun u => viable.all fun v =>
      decide (signature (pin u) = signature (pin v) → u = v)) = true := by
  decide +kernel

private theorem palette :
    (viable.all fun u => (List.range 6).all fun c =>
      [20, 40, 152, 212, 199, 186, 39, 108, 26, 82, 92].any fun i =>
        decide (pin u i = c)) = true := by
  decide +kernel

private theorem signature_of_match {w : ℕ → Fin 6} {u : ℕ} {π : Equiv.Perm (Fin 6)}
    (hu : u ∈ viable) (h : Matches w u π) :
    signature (pin u) = signature (fun i => (w i).val) := by
  apply List.map_congr_left
  intro p hp
  have hi := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp probes_pinned u hu) p hp)
  simp only [← read_pin h hi.1, ← read_pin h hi.2, Fin.val_inj, π.injective.eq_iff]

/-- Viable placements are unique even for words with no properness assumption. -/
theorem placement_unique {w : ℕ → Fin 6} {u v : ℕ} {π σ : Equiv.Perm (Fin 6)}
    (hu : u ∈ viable) (hv : v ∈ viable) (h : Matches w u π) (g : Matches w v σ) :
    u = v ∧ π = σ := by
  have huv := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp separates u hu) v hv)
    ((signature_of_match hu h).trans (signature_of_match hv g).symm)
  subst v
  refine ⟨rfl, Equiv.ext fun x => ?_⟩
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp palette u hu) (π x).val
      (List.mem_range.mpr (π x).isLt))
  have hc : pin u i = (π x).val := of_decide_eq_true hi
  have hp : pin u i < 6 := hc.symm ▸ (π x).isLt
  have hx : w i = x := π.injective (Fin.ext ((read_pin h hp).trans hc))
  rw [← hx]
  exact Fin.ext ((read_pin h hp).trans (read_pin g hp).symm)

end ClassicalSchur.Locked545.SingleMask
