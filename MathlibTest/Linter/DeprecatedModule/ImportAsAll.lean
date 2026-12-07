-- This file tests that `import all` of a deprecated module produces warnings.
-- Core Lean 4 generates deprecation warnings at import time.
module

import all MathlibTest.Linter.DeprecatedModule.ImportBase -- deprecated_module: ignore

/-!
This file imports a deprecated module with `import all`.
-/

/--
info: Deprecated modules

'MathlibTest.Linter.DeprecatedModule.ImportBase' deprecates to
#[Mathlib.Init.Tactic.Linter.DocPrime, Mathlib.Init.Tactic.Linter.DocString]
with message 'Testing public import deprecation'
-/
#guard_msgs in
#show_deprecated_modules
