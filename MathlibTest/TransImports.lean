module

public import Mathlib.Util.TransImports

/--
info: 'MathlibTest.TransImports' has at most 2000 transitive imports

3 starting with "Mathlib.Init.Tactic.Linter.H":
[Mathlib.Init.Tactic.Linter.HashCommandLinter, Mathlib.Init.Tactic.Linter.HaveILetI, Mathlib.Init.Tactic.Linter.Header]
-/
#guard_msgs in
#trans_imports "Mathlib.Init.Tactic.Linter.H" at_most 2000
