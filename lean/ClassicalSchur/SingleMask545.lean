import ClassicalSchur.SingleMaskCert545
import ClassicalSchur.SingleMaskUnique545

/-!
# Recognizing the 23 named families with one partial colouring

Source: schur-numbers f171975fc, s6-start-policy-2026-12-26/family/single-mask.md.

For a proper word on [1,545], membership in the catalogue can be tested
by matching one partial colouring under multiplication modulo 546 and one
global palette permutation. The multiplier is represented by its residue in
[0,546). Uniqueness uses only the seven-site comparison and palette witnesses
after restricting to the viable list. No classification of all proper words
is assumed.
-/

namespace ClassicalSchur.Locked545.SingleMask

open ImageCheck

/-- A match in the word gives a completion of the reference mask in the
inverse orientation. This conclusion does not require properness. -/
theorem Matches.pullback {w : ℕ → Fin 6} {u v : ℕ} {π : Equiv.Perm (Fin 6)}
    (h : Matches w u π) (hv : v.Coprime 546) (huv : u * v % 546 = 1) :
    Completes mask (unitImage v (π ∘ w)) := by
  intro i c hi hi' hk hc
  have he : u * (v * i % 546) % 546 = i := by
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, huv, one_mul,
      Nat.mod_eq_of_lt (by omega)]
  exact h _ c (unit_mul_mod_pos hv hi hi') (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
    (by rwa [he]) hc

/-- In a proper word every occurrence forces a catalogue row and one of the
twenty checked placements. Properness is used in the word's own coordinates. -/
theorem Matches.recognize {w : ℕ → Fin 6} {u : ℕ} {π : Equiv.Perm (Fin 6)}
    (h : Matches w u π) (hw : SchurColoring 545 w) (hu : u ∈ units) :
    InPatterns w ∧ u ∈ viable := by
  obtain ⟨rows, checked⟩ := placements_checked
  obtain ⟨t, ht, allowed⟩ := placement_tree checked hu
  obtain ⟨v, huv, hv⟩ := unit_inverse546 (mem_units.mp hu).2
  have hvu : v * u % 546 = 1 := by rwa [Nat.mul_comm]
  have hm := known_pinMask (h.pullback hv huv)
  have hp : SchurColoring 545 (unitImage u (unitImage v (π ∘ w))) :=
    proper_of_agree (hw.comp_perm π) (fun _ hi => unitImage_inverse_apply hvu hi)
  refine ⟨?_, allowed (hasTarget_of_check hm hp ht)⟩
  obtain ⟨K, hK, σ, hs⟩ := check_sound hm hp ht
  refine ⟨K, hK, π.trans σ, ?_⟩
  intro i c hi hi' hk hc
  simpa only [Function.comp_apply, Equiv.trans_apply, unitImage_inverse_apply hvu hi']
    using hs i c hi hi' hk hc

/-- Every proper catalogue member contains the mask in a viable orientation. -/
theorem placement_of_member {w : ℕ → Fin 6} (hw : SchurColoring 545 w) (h : InPatterns w) :
    ∃ u ∈ viable, ∃ π, Matches w u π := by
  obtain ⟨K, hK, σ, hs⟩ := h
  obtain ⟨u, hu, t, ht⟩ := allReturns K hK
  obtain ⟨π, hπ⟩ := checkReturn_sound hu (known_pinMask hs) (hw.comp_perm σ) ht
  exact ⟨u, hu, σ.trans π, hπ⟩

theorem inPatterns_iff_match {w : ℕ → Fin 6} (hw : SchurColoring 545 w) :
    InPatterns w ↔ ∃ u ∈ units, ∃ π, Matches w u π := by
  constructor
  · intro h
    obtain ⟨u, hu, π, hπ⟩ := placement_of_member hw h
    exact ⟨u, viable_unit hu, π, hπ⟩
  · rintro ⟨u, hu, π, hπ⟩
    exact (hπ.recognize hw hu).1

/-- The normalized multiplier and the global permutation are both unique. -/
theorem unique_match {w : ℕ → Fin 6} (hw : SchurColoring 545 w) (h : InPatterns w) :
    ∃! p : ℕ × Equiv.Perm (Fin 6), p.1 ∈ units ∧ Matches w p.1 p.2 := by
  obtain ⟨u, hu, π, hπ⟩ := placement_of_member hw h
  refine ⟨(u, π), ⟨viable_unit hu, hπ⟩, ?_⟩
  rintro ⟨v, σ⟩ ⟨hv, hσ⟩
  obtain ⟨he, hf⟩ := placement_unique (hσ.recognize hw hv).2 hu hσ hπ
  exact Prod.ext he hf

/-- A proper colouring through 546 must avoid the mask in every orientation. -/
theorem avoid_of_546 {w : ℕ → Fin 6} (hw : SchurColoring 546 w)
    {u : ℕ} (hu : u ∈ units) (π : Equiv.Perm (Fin 6)) : ¬ Matches w u π := by
  intro h
  have member := (h.recognize (hw.mono (by decide)) hu).1
  obtain ⟨_, _, _, _, bound⟩ := member.fixed_distance
  simpa using bound w hw (Equiv.refl _)

end ClassicalSchur.Locked545.SingleMask
