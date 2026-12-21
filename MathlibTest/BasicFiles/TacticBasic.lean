module

import Mathlib.Tactic.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-! Checks that some utilities are available already when importing `Mathlib.Tactic.Basic`. -/

-- Guard against the shake tool modifying our imports
/-- info: [public import Init, public meta import Init, import Mathlib.Tactic.Basic] -/
#guard_msgs in
run_elab Lean.logInfo m!"{(← Lean.MonadEnv.getEnv).imports}"
