module

import Mathlib.Tactic

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-! Checks that some utilities are available already when importing `Mathlib.Tactic`. -/

#guard_msgs (substring := true) in
#find_syntax "test_find_syntax" approx

-- Guard against the shake tool modifying our imports
/-- info: [public import Init, public meta import Init, import Mathlib.Tactic] -/
#guard_msgs in
run_elab Lean.logInfo m!"{(← Lean.MonadEnv.getEnv).imports}"
