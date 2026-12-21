-- This file tests that `import all` of a deprecated module produces warnings.
-- Core Lean 4 generates deprecation warnings at import time.
module

import all MathlibTest.Linter.DeprecatedModule.ImportBase -- deprecated_module: ignore

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-!
This file imports a deprecated module with `import all`.
-/

/--
info: Deprecated modules

'MathlibTest.Linter.DeprecatedModule.ImportBase' deprecates to
#[Mathlib.Tactic.Linter.DocPrime, Mathlib.Tactic.Linter.DocString]
with message 'Testing public import deprecation'
-/
#guard_msgs in
#show_deprecated_modules
