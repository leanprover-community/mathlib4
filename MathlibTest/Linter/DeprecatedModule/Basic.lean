module

public import Mathlib.Init.Tactic.Linter.DocPrime
public import Mathlib.Init.Tactic.Linter.DocString

deprecated_module (since := "2025-04-10")

/--
info: Deprecated modules

'MathlibTest.Linter.DeprecatedModule.Basic' deprecates to
#[Mathlib.Init.Tactic.Linter.DocPrime, Mathlib.Init.Tactic.Linter.DocString]
with no message
-/
#guard_msgs in
#show_deprecated_modules

/--
warning: module is already marked as deprecated
-/
#guard_msgs in
-- Deprecating the current module is possible and replaces previous deprecation information.
deprecated_module "We can also give more details about the deprecation" (since := "2025-04-10")

/--
info: Deprecated modules

'MathlibTest.Linter.DeprecatedModule.Basic' deprecates to
#[Mathlib.Init.Tactic.Linter.DocPrime, Mathlib.Init.Tactic.Linter.DocString]
with message 'We can also give more details about the deprecation'
-/
#guard_msgs in
#show_deprecated_modules
