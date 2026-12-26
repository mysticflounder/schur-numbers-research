import ClassicalSchur.SafeOrderCheck545

/-!
# The 23 catalogue components are distinct even after relabelling

For each pair of catalogue indices, one of eight pairs of sites is pinned in
both masks and has equal colours in exactly one of them. This checks the
incompatibility assertion in the 2026-12-26 start-policy audit,
`family/components.md`, directly on the masks in `LockedData545`.
-/

namespace ClassicalSchur.Locked545

open LockedCore

private def observed (K : List ℕ) (x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ 545 then (K[x - 1]?).getD 6 else 6

private theorem read_observed {K : List ℕ} {w : ℕ → Fin 6} {x : ℕ}
    (h : Completes K w) (hx : observed K x < 6) : (w x).val = observed K x := by
  unfold observed at hx ⊢
  split at hx <;> rename_i hb
  · rw [ite_eq_left hb]
    cases he : K[x - 1]? with
    | none => simp [he] at hx
    | some c => exact h x c hb.1 hb.2 he (by simpa [he] using hx)
  · exact absurd hx (Nat.lt_irrefl _)

private def comparisons : List (ℕ × ℕ) :=
  [(2, 88), (91, 117), (20, 219), (195, 261), (2, 46), (15, 20), (1, 45), (1, 112)]

private def separates (A B : List ℕ) (x y : ℕ) : Bool :=
  decide (observed A x < 6 ∧ observed A y < 6 ∧ observed B x < 6 ∧ observed B y < 6 ∧
    ¬ (observed A x = observed A y ↔ observed B x = observed B y))

private theorem pairwise_check :
    ((List.finRange 23).all fun i => (List.finRange 23).all fun j =>
      i == j || comparisons.any fun p => separates (cores.get i) (cores.get j) p.1 p.2) =
      true := by
  decide +kernel

/-- A word can complete at most one indexed mask, even after independent
permutations of its palette. Properness of the word is unnecessary. -/
theorem unique_family_index {i j : Fin 23} {w : ℕ → Fin 6} {π σ : Equiv.Perm (Fin 6)}
    (hi : Completes (cores.get i) (π ∘ w)) (hj : Completes (cores.get j) (σ ∘ w)) :
    i = j := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp pairwise_check i (List.mem_finRange i))
    j (List.mem_finRange j)
  rw [Bool.or_eq_true] at hc
  rcases hc with he | hd
  · exact eq_of_beq he
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp hd
  unfold separates at hp
  obtain ⟨ha, hb, hc, hd, hne⟩ := of_decide_eq_true hp
  exfalso
  apply hne
  simp only [← read_observed hi ha, ← read_observed hi hb, ← read_observed hj hc,
    ← read_observed hj hd, Function.comp_apply, Fin.val_inj, π.injective.eq_iff,
    σ.injective.eq_iff]

/-- Choose one proper representative of each indexed family. No two
different representatives are joined by a path of proper one-site moves,
even allowing a new global permutation of the colours at each step. -/
theorem distinct_components :
    ∃ h : Fin 23 → ℕ → Fin 6,
      (∀ i : Fin 23, Completes (cores.get i) (h i) ∧ SchurColoring 545 (h i)) ∧
      ∀ i j, i ≠ j → ¬ Relation.ReflTransGen (RenamedMove 545 1) (h i) (h j) := by
  choose h hc hp hr using
    fun i : Fin 23 => SafeCheck.renamed_component (List.get_mem cores i)
  refine ⟨h, fun i => ⟨hc i, hp i⟩, ?_⟩
  intro i j hne path
  obtain ⟨_, π, hi⟩ := (hr i (h j)).mpr path
  exact hne (unique_family_index (σ := Equiv.refl _) hi (hc j))

end ClassicalSchur.Locked545
