/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalExchangeSound546
import ClassicalSchur.TerminalExchangeTree546.K30Roots
import ClassicalSchur.TerminalExchangeTree546.K30S000
import ClassicalSchur.TerminalExchangeTree546.K30S001
import ClassicalSchur.TerminalExchangeTree546.K30S002
import ClassicalSchur.TerminalExchangeTree546.K30S003
import ClassicalSchur.TerminalExchangeTree546.K30S004
import ClassicalSchur.TerminalExchangeTree546.K30S005
import ClassicalSchur.TerminalExchangeTree546.K30S006
import ClassicalSchur.TerminalExchangeTree546.K30S007
import ClassicalSchur.TerminalExchangeTree546.K30S008
import ClassicalSchur.TerminalExchangeTree546.K30S009
import ClassicalSchur.TerminalExchangeTree546.K30S010
import ClassicalSchur.TerminalExchangeTree546.K30S011
import ClassicalSchur.TerminalExchangeTree546.K30S012
import ClassicalSchur.TerminalExchangeTree546.K30S013
import ClassicalSchur.TerminalExchangeTree546.K30S014
import ClassicalSchur.TerminalExchangeTree546.K30S015
import ClassicalSchur.TerminalExchangeTree546.K30S016
import ClassicalSchur.TerminalExchangeTree546.K30S017
import ClassicalSchur.TerminalExchangeTree546.K30S018
import ClassicalSchur.TerminalExchangeTree546.K30S019

/-! The shards for 30 members and 11 marked ones, from the starting states to the empty stack. -/

namespace ClassicalSchur.TerminalExchangeTree546.K30
open TerminalExchange546 TerminalExchangeSound546

theorem closed {S J : Finset ℕ} (hS : Marked S J) (hm : (S.erase 546).card = 29)
    (hn : J.card = 11) : False := by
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
  have h := shard_sound hS shard15 h
  have h := shard_sound hS shard16 h
  have h := shard_sound hS shard17 h
  have h := shard_sound hS shard18 h
  have h := shard_sound hS shard19 h
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

end ClassicalSchur.TerminalExchangeTree546.K30
