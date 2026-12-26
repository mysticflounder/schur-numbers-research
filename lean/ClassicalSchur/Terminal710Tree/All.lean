/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Terminal710Tree.Shards
import ClassicalSchur.Terminal710Run

namespace ClassicalSchur.Terminal710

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
  have h := shard_sound hs hk shard5 h
  have h := shard_sound hs hk shard6 h
  have h := shard_sound hs hk shard7 h
  have h := shard_sound hs hk shard8 h
  have h := shard_sound hs hk shard9 h
  have h := shard_sound hs hk shard10 h
  have h := shard_sound hs hk shard11 h
  have h := shard_sound hs hk shard12 h
  have h := shard_sound hs hk shard13 h
  have h := shard_sound hs hk shard14 h
  have h := shard_sound hs hk shard15 h
  have h := shard_sound hs hk shard16 h
  have h := shard_sound hs hk shard17 h
  have h := shard_sound hs hk shard18 h
  have h := shard_sound hs hk shard19 h
  have h := shard_sound hs hk shard20 h
  have h := shard_sound hs hk shard21 h
  have h := shard_sound hs hk shard22 h
  have h := shard_sound hs hk shard23 h
  have h := shard_sound hs hk shard24 h
  have h := shard_sound hs hk shard25 h
  have h := shard_sound hs hk shard26 h
  have h := shard_sound hs hk shard27 h
  have h := shard_sound hs hk shard28 h
  have h := shard_sound hs hk shard29 h
  have h := shard_sound hs hk shard30 h
  have h := shard_sound hs hk shard31 h
  have h := shard_sound hs hk shard32 h
  have h := shard_sound hs hk shard33 h
  have h := shard_sound hs hk shard34 h
  have h := shard_sound hs hk shard35 h
  have h := shard_sound hs hk shard36 h
  have h := shard_sound hs hk shard37 h
  have h := shard_sound hs hk shard38 h
  have h := shard_sound hs hk shard39 h
  have h := shard_sound hs hk shard40 h
  have h := shard_sound hs hk shard41 h
  have h := shard_sound hs hk shard42 h
  have h := shard_sound hs hk shard43 h
  have h := shard_sound hs hk shard44 h
  obtain ⟨_, hmem, _⟩ := h
  exact List.not_mem_nil hmem

end ClassicalSchur.Terminal710
