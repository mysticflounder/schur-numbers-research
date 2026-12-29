/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.TerminalExchangeTree546.K28Stacks

namespace ClassicalSchur.TerminalExchangeTree546.K28
open TerminalExchangeCheck546

theorem roots_eq : eqStates (roots 27 15) stack0 = true := by
  decide +kernel

end ClassicalSchur.TerminalExchangeTree546.K28
