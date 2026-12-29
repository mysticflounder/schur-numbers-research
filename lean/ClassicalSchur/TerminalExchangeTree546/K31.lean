/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalExchangeSound546
import ClassicalSchur.TerminalExchangeTree546.K31Roots
import ClassicalSchur.TerminalExchangeTree546.K31S000
import ClassicalSchur.TerminalExchangeTree546.K31S001
import ClassicalSchur.TerminalExchangeTree546.K31S002
import ClassicalSchur.TerminalExchangeTree546.K31S003
import ClassicalSchur.TerminalExchangeTree546.K31S004
import ClassicalSchur.TerminalExchangeTree546.K31S005
import ClassicalSchur.TerminalExchangeTree546.K31S006
import ClassicalSchur.TerminalExchangeTree546.K31S007
import ClassicalSchur.TerminalExchangeTree546.K31S008
import ClassicalSchur.TerminalExchangeTree546.K31S009
import ClassicalSchur.TerminalExchangeTree546.K31S010
import ClassicalSchur.TerminalExchangeTree546.K31S011
import ClassicalSchur.TerminalExchangeTree546.K31S012
import ClassicalSchur.TerminalExchangeTree546.K31S013
import ClassicalSchur.TerminalExchangeTree546.K31S014
import ClassicalSchur.TerminalExchangeTree546.K31S015
import ClassicalSchur.TerminalExchangeTree546.K31S016
import ClassicalSchur.TerminalExchangeTree546.K31S017
import ClassicalSchur.TerminalExchangeTree546.K31S018
import ClassicalSchur.TerminalExchangeTree546.K31S019
import ClassicalSchur.TerminalExchangeTree546.K31S020
import ClassicalSchur.TerminalExchangeTree546.K31S021
import ClassicalSchur.TerminalExchangeTree546.K31S022
import ClassicalSchur.TerminalExchangeTree546.K31S023

/-! The shards for 31 members and 8 marked ones, from the starting states to the empty stack. -/

namespace ClassicalSchur.TerminalExchangeTree546.K31
open TerminalExchange546 TerminalExchangeSound546

theorem closed {S J : Finset ℕ} (hS : Marked S J) (hm : (S.erase 546).card = 30)
    (hn : J.card = 8) : False := by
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
  have h := shard_sound hS shard20 h
  have h := shard_sound hS shard21 h
  have h := shard_sound hS shard22 h
  have h := shard_sound hS shard23 h
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

end ClassicalSchur.TerminalExchangeTree546.K31
