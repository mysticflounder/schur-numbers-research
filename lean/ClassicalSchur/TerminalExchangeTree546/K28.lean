/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalExchangeSound546
import ClassicalSchur.TerminalExchangeTree546.K28Roots
import ClassicalSchur.TerminalExchangeTree546.K28S000
import ClassicalSchur.TerminalExchangeTree546.K28S001

/-! The shards for 28 members and 15 marked ones, from the starting states to the empty stack. -/

namespace ClassicalSchur.TerminalExchangeTree546.K28
open TerminalExchange546 TerminalExchangeSound546

theorem closed {S J : Finset ℕ} (hS : Marked S J) (hm : (S.erase 546).card = 27)
    (hn : J.card = 15) : False := by
  have h := eqStates_spec _ _ roots_eq ▸ roots_alive hS hm hn (by norm_num)
  have h := shard_sound hS shard0 h
  have h := shard_sound hS shard1 h
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

end ClassicalSchur.TerminalExchangeTree546.K28
