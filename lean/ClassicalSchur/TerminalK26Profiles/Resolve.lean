/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalK26Profiles.Combine
import ClassicalSchur.TerminalK26Profiles.Lower
import ClassicalSchur.TerminalK26Profiles.Upper0
import ClassicalSchur.TerminalK26Profiles.Upper1
import ClassicalSchur.TerminalK26Profiles.Upper2
import ClassicalSchur.TerminalK26Profiles.Upper3
import ClassicalSchur.TerminalK26Profiles.Upper4
import ClassicalSchur.TerminalK26Profiles.Upper5
import ClassicalSchur.TerminalK26Profiles.Upper6
import ClassicalSchur.TerminalK26Profiles.Upper7

namespace OddAudit

private theorem checkedLifts : ∀ b ∈ liveList, Higher [] b.reverse := by
  intro b hb
  simp only [liveList, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solvedR0
  · exact solvedR1
  · exact solvedR2
  · exact solvedR3
  · exact solvedR4
  · exact solvedR5
  · exact solvedR6
  · exact solvedR7

/-- The 273 odd targets cannot be covered with exact multiplicity one. -/
theorem impossible_odd : NoOddPartition :=
  at_odd_partition doneP checkedLifts

end OddAudit
