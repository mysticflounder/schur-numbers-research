/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalExchangeTree546.K30Stacks

namespace ClassicalSchur.TerminalExchangeTree546.K30
open TerminalExchangeCheck546

theorem roots_eq : eqStates (roots 29 11) stack0 = true := by
  decide +kernel

end ClassicalSchur.TerminalExchangeTree546.K30
