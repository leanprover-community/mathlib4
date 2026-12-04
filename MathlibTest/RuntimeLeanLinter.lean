/-
Copyright (c) 2026 Slavomir Kaslev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Slavomir Kaslev
-/
module

public meta import Mathlib.Util.GetAllModules
public import Mathlib.Util.GetAllModules

import Batteries.Tactic.SeqFocus
import Lean.Elab.Command
import Mathlib.Init
import Mathlib.Util.AssertNoSorry

/-
Tests for the `runtimeLean` linter, which checks this module like a Mathlib module.
* `Mathlib.Util.GetAllModules` needs Lean at runtime, so its `public import` is reported, and its
  `public meta import` is not.
* `Lean.Elab.Command` is a `Lean` module.
* `Batteries.Tactic.SeqFocus` is a tactic module that only `meta import`s Lean, so it is not
  reported.
* `Mathlib.Init` and `Mathlib.Util.AssertNoSorry` are checked Mathlib modules, so they are checked
  when they are compiled instead.

The header linter runs on the first command, so this file has no module doc-string, and the
missing doc-string is reported as well.
-/

set_option linter.style.header true

/--
warning: The module doc-string for a file should be the first command after the imports
and any necessary `set_option` commands.
Please, add a module doc-string (`/-! ... -/`) before `example :=
  trivial`.

Hint: Type `m(odule docstring) + [tab]` to insert a template via snippet.

Note: This linter can be disabled with `set_option linter.style.header false`
---
warning: This import puts a `Lean` module into the runtime import closure of this module, so that executables that use this module link the Lean compiler:
Mathlib.Util.GetAllModules → Lean.Util.Path

Hint: Use `meta import` for Lean, and for the modules that need Lean at runtime (see `Mathlib.Linter.RuntimeLean.mayUseLeanAtRuntime`). If a definition in this file needs a declaration from Mathlib.Util.GetAllModules at runtime, also import the module that contains it.
  public m̲e̲t̲a̲ ̲import Mathlib.Util.GetAllModules

Note: This linter can be disabled with `set_option linter.runtimeLean false`
---
warning: This import puts a `Lean` module into the runtime import closure of this module, so that executables that use this module link the Lean compiler:
Lean.Elab.Command

Hint: Use `meta import` for Lean, and for the modules that need Lean at runtime (see `Mathlib.Linter.RuntimeLean.mayUseLeanAtRuntime`). If a definition in this file needs a declaration from Lean.Elab.Command at runtime, also import the module that contains it.
  m̲e̲t̲a̲ ̲import Lean.Elab.Command

Note: This linter can be disabled with `set_option linter.runtimeLean false`
-/
#guard_msgs in
example := trivial
