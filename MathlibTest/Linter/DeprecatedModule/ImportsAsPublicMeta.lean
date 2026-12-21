-- This file tests that `public meta import` of a deprecated module produces warnings.
-- Core Lean 4 generates deprecation warnings at import time.
module --deprecated_module: ignore

public meta import MathlibTest.Linter.DeprecatedModule.ImportBase

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-!
This file imports a deprecated module with `public meta import`.
-/

/--
info: Deprecated modules

'MathlibTest.Linter.DeprecatedModule.ImportBase' deprecates to
#[Mathlib.Tactic.Linter.DocPrime, Mathlib.Tactic.Linter.DocString]
with message 'Testing public import deprecation'
-/
#guard_msgs in
#show_deprecated_modules
