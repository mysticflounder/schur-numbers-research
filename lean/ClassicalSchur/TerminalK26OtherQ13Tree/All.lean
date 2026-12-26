/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26OtherQ13Tree.Shards
import ClassicalSchur.Terminal710Run
namespace ClassicalSchur.TerminalK26OtherQ13
open ClassicalSchur.Terminal710
theorem closed {A : Finset Nat}
    (hs : ∀ {pre suf : List Cell} {c : Cell}, Fits (pre ++ c :: suf) A → maySplit c = true →
      ∃ u ∈ children pre suf c, Fits u A)
    (hk : ∀ i : Nat, i < 1024 → ∀ L : List Cell, Fits L A → kill (entry db i) L = false)
    (hroot : Fits root A) : False := by
  have h : ∃ L ∈ stack0, Fits L A := ⟨root, by simp [stack0, root], hroot⟩
  have h := shard_sound hs hk shard0 h
  have h := shard_sound hs hk shard1 h
  have h := shard_sound hs hk shard2 h
  have h := shard_sound hs hk shard3 h
  have h := shard_sound hs hk shard4 h
  obtain ⟨_, hmem, _⟩ := h
  exact List.not_mem_nil hmem
end ClassicalSchur.TerminalK26OtherQ13
