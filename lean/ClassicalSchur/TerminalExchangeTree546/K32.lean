/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalExchangeSound546
import ClassicalSchur.TerminalExchangeTree546.K32Roots
import ClassicalSchur.TerminalExchangeTree546.K32S000
import ClassicalSchur.TerminalExchangeTree546.K32S001
import ClassicalSchur.TerminalExchangeTree546.K32S002
import ClassicalSchur.TerminalExchangeTree546.K32S003
import ClassicalSchur.TerminalExchangeTree546.K32S004
import ClassicalSchur.TerminalExchangeTree546.K32S005
import ClassicalSchur.TerminalExchangeTree546.K32S006
import ClassicalSchur.TerminalExchangeTree546.K32S007
import ClassicalSchur.TerminalExchangeTree546.K32S008
import ClassicalSchur.TerminalExchangeTree546.K32S009
import ClassicalSchur.TerminalExchangeTree546.K32S010
import ClassicalSchur.TerminalExchangeTree546.K32S011
import ClassicalSchur.TerminalExchangeTree546.K32S012
import ClassicalSchur.TerminalExchangeTree546.K32S013
import ClassicalSchur.TerminalExchangeTree546.K32S014
import ClassicalSchur.TerminalExchangeTree546.K32S015
import ClassicalSchur.TerminalExchangeTree546.K32S016
import ClassicalSchur.TerminalExchangeTree546.K32S017
import ClassicalSchur.TerminalExchangeTree546.K32S018
import ClassicalSchur.TerminalExchangeTree546.K32S019
import ClassicalSchur.TerminalExchangeTree546.K32S020
import ClassicalSchur.TerminalExchangeTree546.K32S021
import ClassicalSchur.TerminalExchangeTree546.K32S022
import ClassicalSchur.TerminalExchangeTree546.K32S023
import ClassicalSchur.TerminalExchangeTree546.K32S024
import ClassicalSchur.TerminalExchangeTree546.K32S025
import ClassicalSchur.TerminalExchangeTree546.K32S026
import ClassicalSchur.TerminalExchangeTree546.K32S027
import ClassicalSchur.TerminalExchangeTree546.K32S028
import ClassicalSchur.TerminalExchangeTree546.K32S029
import ClassicalSchur.TerminalExchangeTree546.K32S030
import ClassicalSchur.TerminalExchangeTree546.K32S031
import ClassicalSchur.TerminalExchangeTree546.K32S032
import ClassicalSchur.TerminalExchangeTree546.K32S033

/-! The shards for 32 members and 1 marked ones, from the starting states to the empty stack. -/

namespace ClassicalSchur.TerminalExchangeTree546.K32
open TerminalExchange546 TerminalExchangeSound546

theorem closed {S J : Finset ℕ} (hS : Marked S J) (hm : (S.erase 546).card = 31)
    (hn : J.card = 1) : False := by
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
  have h := shard_sound hS shard24 h
  have h := shard_sound hS shard25 h
  have h := shard_sound hS shard26 h
  have h := shard_sound hS shard27 h
  have h := shard_sound hS shard28 h
  have h := shard_sound hS shard29 h
  have h := shard_sound hS shard30 h
  have h := shard_sound hS shard31 h
  have h := shard_sound hS shard32 h
  have h := shard_sound hS shard33 h
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

end ClassicalSchur.TerminalExchangeTree546.K32
