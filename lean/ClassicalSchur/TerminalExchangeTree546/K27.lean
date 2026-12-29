/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalExchangeSound546
import ClassicalSchur.TerminalExchangeTree546.K27Roots
import ClassicalSchur.TerminalExchangeTree546.K27S000
import ClassicalSchur.TerminalExchangeTree546.K27S001
import ClassicalSchur.TerminalExchangeTree546.K27S002
import ClassicalSchur.TerminalExchangeTree546.K27S003
import ClassicalSchur.TerminalExchangeTree546.K27S004
import ClassicalSchur.TerminalExchangeTree546.K27S005
import ClassicalSchur.TerminalExchangeTree546.K27S006
import ClassicalSchur.TerminalExchangeTree546.K27S007
import ClassicalSchur.TerminalExchangeTree546.K27S008
import ClassicalSchur.TerminalExchangeTree546.K27S009
import ClassicalSchur.TerminalExchangeTree546.K27S010
import ClassicalSchur.TerminalExchangeTree546.K27S011
import ClassicalSchur.TerminalExchangeTree546.K27S012
import ClassicalSchur.TerminalExchangeTree546.K27S013
import ClassicalSchur.TerminalExchangeTree546.K27S014

/-! The shards for 27 members and 17 marked ones, from the starting states to the empty stack. -/

namespace ClassicalSchur.TerminalExchangeTree546.K27
open TerminalExchange546 TerminalExchangeSound546

theorem closed {S J : Finset ℕ} (hS : Marked S J) (hm : (S.erase 546).card = 26)
    (hn : J.card = 17) : False := by
  have h := eqStates_spec _ _ roots_eq ▸ roots_alive hS hm hn (by norm_num)
  have h := shard_sound hS shard0 h
  have h := shard_sound hS shard1 h
  have h := shard_sound hS shard2 h
  have h := shard_sound hS shard3 h
  have h := shard_sound hS shard4 h
  have h := shard_sound hS shard5 h
  have h := shard_sound hS shard6 h
  have h := shard_sound hS shard7 h
  have h := shard_sound hS shard8 h
  have h := shard_sound hS shard9 h
  have h := shard_sound hS shard10 h
  have h := shard_sound hS shard11 h
  have h := shard_sound hS shard12 h
  have h := shard_sound hS shard13 h
  have h := shard_sound hS shard14 h
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

end ClassicalSchur.TerminalExchangeTree546.K27
