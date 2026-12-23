/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalRun546
import ClassicalSchur.TerminalTree546.S000
import ClassicalSchur.TerminalTree546.S001
import ClassicalSchur.TerminalTree546.S002
import ClassicalSchur.TerminalTree546.S003
import ClassicalSchur.TerminalTree546.S004
import ClassicalSchur.TerminalTree546.S005
import ClassicalSchur.TerminalTree546.S006
import ClassicalSchur.TerminalTree546.S007
import ClassicalSchur.TerminalTree546.S008
import ClassicalSchur.TerminalTree546.S009
import ClassicalSchur.TerminalTree546.S010
import ClassicalSchur.TerminalTree546.S011
import ClassicalSchur.TerminalTree546.S012
import ClassicalSchur.TerminalTree546.S013
import ClassicalSchur.TerminalTree546.S014
import ClassicalSchur.TerminalTree546.S015
import ClassicalSchur.TerminalTree546.S016
import ClassicalSchur.TerminalTree546.S017
import ClassicalSchur.TerminalTree546.S018
import ClassicalSchur.TerminalTree546.S019
import ClassicalSchur.TerminalTree546.S020
import ClassicalSchur.TerminalTree546.S021
import ClassicalSchur.TerminalTree546.S022
import ClassicalSchur.TerminalTree546.S023
import ClassicalSchur.TerminalTree546.S024
import ClassicalSchur.TerminalTree546.S025
import ClassicalSchur.TerminalTree546.S026
import ClassicalSchur.TerminalTree546.S027
import ClassicalSchur.TerminalTree546.S028
import ClassicalSchur.TerminalTree546.S029
import ClassicalSchur.TerminalTree546.S030
import ClassicalSchur.TerminalTree546.S031
import ClassicalSchur.TerminalTree546.S032
import ClassicalSchur.TerminalTree546.S033
import ClassicalSchur.TerminalTree546.S034
import ClassicalSchur.TerminalTree546.S035
import ClassicalSchur.TerminalTree546.S036
import ClassicalSchur.TerminalTree546.S037
import ClassicalSchur.TerminalTree546.S038
import ClassicalSchur.TerminalTree546.S039
import ClassicalSchur.TerminalTree546.S040
import ClassicalSchur.TerminalTree546.S041
import ClassicalSchur.TerminalTree546.S042
import ClassicalSchur.TerminalTree546.S043
import ClassicalSchur.TerminalTree546.S044
import ClassicalSchur.TerminalTree546.S045
import ClassicalSchur.TerminalTree546.S046
import ClassicalSchur.TerminalTree546.S047
import ClassicalSchur.TerminalTree546.S048
import ClassicalSchur.TerminalTree546.S049
import ClassicalSchur.TerminalTree546.S050
import ClassicalSchur.TerminalTree546.S051
import ClassicalSchur.TerminalTree546.S052
import ClassicalSchur.TerminalTree546.S053
import ClassicalSchur.TerminalTree546.S054
import ClassicalSchur.TerminalTree546.S055
import ClassicalSchur.TerminalTree546.S056
import ClassicalSchur.TerminalTree546.S057
import ClassicalSchur.TerminalTree546.S058
import ClassicalSchur.TerminalTree546.S059

/-! The shards in order, from the 24 root states to the empty stack. -/

namespace ClassicalSchur.TerminalTree546
open TerminalInequality546 TerminalRun546

theorem closed {A : Finset ℕ} (hA : Good A) (h : Live A stack0) : False := by
  have h := shard_sound hA shard0 h
  have h := shard_sound hA shard1 h
  have h := shard_sound hA shard2 h
  have h := shard_sound hA shard3 h
  have h := shard_sound hA shard4 h
  have h := shard_sound hA shard5 h
  have h := shard_sound hA shard6 h
  have h := shard_sound hA shard7 h
  have h := shard_sound hA shard8 h
  have h := shard_sound hA shard9 h
  have h := shard_sound hA shard10 h
  have h := shard_sound hA shard11 h
  have h := shard_sound hA shard12 h
  have h := shard_sound hA shard13 h
  have h := shard_sound hA shard14 h
  have h := shard_sound hA shard15 h
  have h := shard_sound hA shard16 h
  have h := shard_sound hA shard17 h
  have h := shard_sound hA shard18 h
  have h := shard_sound hA shard19 h
  have h := shard_sound hA shard20 h
  have h := shard_sound hA shard21 h
  have h := shard_sound hA shard22 h
  have h := shard_sound hA shard23 h
  have h := shard_sound hA shard24 h
  have h := shard_sound hA shard25 h
  have h := shard_sound hA shard26 h
  have h := shard_sound hA shard27 h
  have h := shard_sound hA shard28 h
  have h := shard_sound hA shard29 h
  have h := shard_sound hA shard30 h
  have h := shard_sound hA shard31 h
  have h := shard_sound hA shard32 h
  have h := shard_sound hA shard33 h
  have h := shard_sound hA shard34 h
  have h := shard_sound hA shard35 h
  have h := shard_sound hA shard36 h
  have h := shard_sound hA shard37 h
  have h := shard_sound hA shard38 h
  have h := shard_sound hA shard39 h
  have h := shard_sound hA shard40 h
  have h := shard_sound hA shard41 h
  have h := shard_sound hA shard42 h
  have h := shard_sound hA shard43 h
  have h := shard_sound hA shard44 h
  have h := shard_sound hA shard45 h
  have h := shard_sound hA shard46 h
  have h := shard_sound hA shard47 h
  have h := shard_sound hA shard48 h
  have h := shard_sound hA shard49 h
  have h := shard_sound hA shard50 h
  have h := shard_sound hA shard51 h
  have h := shard_sound hA shard52 h
  have h := shard_sound hA shard53 h
  have h := shard_sound hA shard54 h
  have h := shard_sound hA shard55 h
  have h := shard_sound hA shard56 h
  have h := shard_sound hA shard57 h
  have h := shard_sound hA shard58 h
  have h := shard_sound hA shard59 h
  obtain ⟨s, hs, _⟩ := h
  exact List.not_mem_nil hs

end ClassicalSchur.TerminalTree546
