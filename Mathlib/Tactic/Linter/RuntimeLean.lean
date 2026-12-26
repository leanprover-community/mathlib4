/-
Copyright (c) 2026 Slavomir Kaslev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Slavomir Kaslev
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Hint
public meta import Lean.Util.Path

-- This file is imported by the Header linter, hence has no mathlib imports.

/-! # The `runtimeLean` linter

A module whose runtime import closure (the modules reachable through imports that are not
`meta`) contains a `Lean.*` module initializes the whole Lean compiler when it is initialized.
An executable that uses a computable definition from such a module then links most of the
compiler, and is more than 100 MB instead of a few MB.

The `runtimeLean` linter reports the imports that put a `Lean.*` module into the runtime import
closure of a Mathlib module. Only the Lean API extensions in `Mathlib.Lean` and a few other modules
need Lean at runtime, see `Mathlib.Linter.RuntimeLean.mayUseLeanAtRuntime`. Tactics are `meta`
code, so they can import Lean with `meta import`, and other modules can import them normally.
Imports of a module that needs Lean at runtime should be `meta import`s: these still make the
declarations of the imported module available, but do not put its code in the runtime closure.

The linter is run by the header linter, on the imports of the current module. It checks the
imports of checked modules that are not checked themselves: those are checked when they are
compiled.

## Implementation

The imports of a module's dependencies are not all loaded when the module is elaborated: under the
module system, the private imports of an imported module are not. Hence each module records in the
environment extension `leanPathExt` whether its runtime import closure contains a `Lean.*` module,
together with a path of imports to one. The record of a module is computed when its imports are
loaded, from the records of its direct imports. Modules that were compiled without this extension
(e.g. Lean itself, or Mathlib's dependencies) are traversed instead; the imports of modules that are
not loaded are read from their `.olean` files.

The test `MathlibTest/RuntimeLean.lean` checks all of Mathlib at once, and that the records of
`leanPathExt` agree with the import graph.
-/

meta section

namespace Mathlib.Linter

open Lean Elab Command

/--
The `runtimeLean` linter reports the imports of a Mathlib module that put a `Lean.*` module into
its runtime import closure, i.e. that should be `meta import`s.
-/
public register_option linter.runtimeLean : Bool := {
  defValue := true
  descr := "enable the runtimeLean linter"
}

namespace RuntimeLean

/-- Modules outside `Mathlib.Lean` that need Lean at runtime. -/
public def exceptions : List Name := [
  -- Defines instances on `Lean.Expr` for use in tactics.
  `Mathlib.Algebra.Expr,
  -- Functions on the file system, for scripts.
  `Mathlib.Util.GetAllModules,
  -- Functions in `MetaM`, for use in tactics.
  `Mathlib.Util.Qq]

/-- Mathlib modules that may have a `Lean.*` module in their runtime import closure: the Lean API
extensions in `Mathlib.Lean`, the `exceptions`, and `Mathlib` itself. -/
public def mayUseLeanAtRuntime (n : Name) : Bool :=
  n == `Mathlib || (`Mathlib.Lean).isPrefixOf n || exceptions.contains n

/-- Modules outside Mathlib that are checked like Mathlib modules: the linter's tests. -/
def testModules : List Name := [`MathlibTest.RuntimeLeanLinter]

/-- Whether the runtime import closure of module `n` must not contain a `Lean.*` module. -/
public def isChecked (n : Name) : Bool :=
  n.getRoot == `Mathlib && !mayUseLeanAtRuntime n || testModules.contains n

/-- The state of `leanPathExt` for the current module. -/
public structure State where
  /-- The direct imports of the current module that are not `meta` and whose runtime import
  closure contains a `Lean.*` module, each with a path of imports from it to such a module. -/
  leanImports : Array (Name × List Name) := #[]
  deriving Inhabited

/-- Reads the imports of module `n` from its `.olean` file.

The compacted region of the file is never freed, as the returned imports point into it. This is
only done for the few modules that are reached through private imports of modules compiled without
`leanPathExt`. -/
def readImports (n : Name) : IO (Array Import) := do
  let (data, _) ← readModuleData (← findOLean n)
  return data.imports

/-- A path of imports that are not `meta` from module `n` to a `Lean.*` module, if there is one.

`entries` are the entries of `leanPathExt` of the imported modules. A module with an entry is not
traversed. Results are cached in the state. -/
partial def leanPath? (env : Environment) (entries : Array (Array (List Name))) (n : Name) :
    StateRefT (NameMap (Option (List Name))) IO (Option (List Name)) := do
  if let some r := (← get).find? n then return r
  let r ← do
    if n.getRoot == `Lean then
      pure (some [n])
    -- `Init` does not import other libraries.
    else if n.getRoot == `Init then
      pure none
    else
      let idx? := env.getModuleIdx? n
      if let some p := idx?.bind (entries[·]?) |>.bind (·[0]?) then
        pure (if p.isEmpty then none else some (n :: p))
      else
        let imports ← match idx? with
          | some idx => pure env.header.moduleData[idx]!.imports
          -- If the file cannot be read, the module is not reported: `MathlibTest/RuntimeLean.lean`
          -- still checks it.
          | none => try readImports n catch _ => pure #[]
        let mut r := none
        for i in imports do
          unless i.isMeta do
            if let some p ← leanPath? env entries i.module then
              r := some (n :: p)
              break
        pure r
  modify (·.insert n r)
  return r

/-- The direct imports of the module with environment `env` that are not `meta` and whose runtime
import closure contains a `Lean.*` module, each with a path of imports from it to such a module.
`entries` are the entries of `leanPathExt` of the imported modules. -/
def computeLeanImports (env : Environment) (entries : Array (Array (List Name))) :
    IO (Array (Name × List Name)) := StateRefT'.run' (s := {}) do
  let mut r := #[]
  for i in env.header.imports do
    unless i.isMeta do
      if let some p ← leanPath? env entries i.module then
        r := r.push (i.module, p)
  return r

/-- For each module, a path of imports that are not `meta` from one of its direct imports to a
`Lean.*` module, or `[]` if its runtime import closure contains no `Lean.*` module.

Each module compiled with this extension exports exactly one entry. -/
public initialize leanPathExt : PersistentEnvExtension (List Name) Unit State ←
  registerPersistentEnvExtension {
    mkInitial := pure {}
    addImportedFn := fun entries => do
      return { leanImports := ← computeLeanImports (← read).env entries }
    addEntryFn := fun s _ => s
    exportEntriesFn := fun s => #[(s.leanImports[0]?.map (·.2)).getD []]
  }

end RuntimeLean

open RuntimeLean

/--
Runs the `runtimeLean` linter on the imports `imports` of the current module `mainModule`, given
with their syntax. Returns the imports that put a `Lean.*` module into the runtime import closure
of a checked module, with a message for each.
-/
public def runtimeLeanCheck (mainModule : Name) (imports : Array (Import × Syntax)) :
    CommandElabM (Array (Syntax × MessageData)) := do
  unless Linter.getLinterValue linter.runtimeLean (← Linter.getLinterOptions) do
    return #[]
  unless isChecked mainModule do
    return #[]
  let leanImports := (leanPathExt.getState (← getEnv)).leanImports
  let mut msgs := #[]
  for (i, stx) in imports do
    -- Imports of other checked modules are reported in those modules.
    if i.isMeta || isChecked i.module then
      continue
    let some (_, path) := leanImports.find? (·.1 == i.module) | continue
    let hint ← liftCoreM <| MessageData.hint
      m!"Use `meta import` for Lean, and for the modules that need Lean at runtime (see \
        `Mathlib.Linter.RuntimeLean.mayUseLeanAtRuntime`). If a definition in this file needs a \
        declaration from {i.module} at runtime, also import the module that contains it."
      #[{ suggestion := toString { i with isMeta := true } }] stx
    msgs := msgs.push (stx, m!"This import puts a `Lean` module into the runtime import closure \
      of this module, so that executables that use this module link the Lean compiler:\n\
      {" → ".intercalate (path.map toString)}" ++ hint)
  return msgs

end Mathlib.Linter
