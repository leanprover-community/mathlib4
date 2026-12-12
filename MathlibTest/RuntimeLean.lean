import Mathlib

/-!
# Mathlib modules do not load the Lean compiler at runtime

A module whose runtime import closure (the modules reachable through imports that are not
`meta`) contains a `Lean.*` module initializes the whole Lean compiler when it is initialized.
An executable that uses a computable definition from such a module then links most of the
compiler, and is more than 100 MB instead of a few MB.

Only the Lean API extensions in `Mathlib.Lean` and a few other modules may therefore have a
`Lean.*` module in their runtime closure (see `Mathlib.Linter.RuntimeLean.mayUseLeanAtRuntime`).
Tactics are `meta` code, so they import Lean with `meta import`, which still makes its
declarations available, but does not put its code in the runtime closure. Modules that need Lean
at runtime must be imported with `meta import` as well.

This test is not a `module`, so that `import Mathlib` loads every module that is reachable by
any import, with the import headers of each module. It checks every other Mathlib module, and that
the records of the `runtimeLean` linter agree with the import graph. The linter reports these
imports when each module is compiled.

If this test fails in your PR, change the reported import to a `meta import`. If a definition
in the file needs a declaration from the imported file at runtime, also add an ordinary import
of the module that contains that declaration (Lean suggests one).
-/

open Lean Mathlib.Linter.RuntimeLean

namespace MathlibTest.RuntimeLean

/-- The imports that are not `meta` of every loaded module. -/
def runtimeImports (env : Environment) : Std.HashMap Name (Array Name) := Id.run do
  let mut g := {}
  for n in env.header.moduleNames, d in env.header.moduleData do
    g := g.insert n (d.imports.filterMap fun i => if i.isMeta then none else some i.module)
  return g

/-- If the runtime closure of `n` contains a `Lean.*` module, an import of `n` on a path to it
(`n` itself for a `Lean.*` module). -/
partial def leanVia (g : Std.HashMap Name (Array Name)) (n : Name) :
    StateM (Std.HashMap Name (Option Name)) (Option Name) := do
  if let some r := (← get)[n]? then return r
  let r ← if n.getRoot == `Lean then pure (some n) else do
    let mut r := none
    for b in g.getD n #[] do
      if (← leanVia g b).isSome then
        r := some b
        break
    pure r
  modify (·.insert n r)
  return r

/-- The path from `n` to a `Lean.*` module recorded by `leanVia`. -/
partial def pathToLean (cache : Std.HashMap Name (Option Name)) (n : Name) : List Name :=
  match cache[n]? with
  | some (some b) => if b == n then [n] else n :: pathToLean cache b
  | _ => [n]

/-- Checks that only the modules allowed by `mayUseLeanAtRuntime` have a `Lean.*` module in their
runtime closure. -/
def check : CoreM Unit := do
  let env ← getEnv
  let g := runtimeImports env
  let mut cache := {}
  let mut errs : Array MessageData := #[]
  for a in env.header.moduleNames do
    unless a.getRoot == `Mathlib && !mayUseLeanAtRuntime a do continue
    for b in g.getD a #[] do
      -- Paths to Lean leave the checked modules at an import like this one.
      unless b.getRoot != `Mathlib || mayUseLeanAtRuntime b do continue
      let (via, c) := (leanVia g b).run cache
      cache := c
      if via.isSome then
        let path := " → ".intercalate (pathToLean cache b |>.map toString)
        errs := errs.push m!"{a}: `import {b}` ({path})"
  for a in env.header.moduleNames, idx in [:env.header.moduleNames.size] do
    let some (p : List Name) := (leanPathExt.getModuleEntries env idx)[0]? | continue
    let (via, c) := (leanVia g a).run cache
    cache := c
    if p.isEmpty != via.isNone then
      let found := if via.isSome then m!"{pathToLean cache a}" else m!"no path to Lean"
      errs := errs.push m!"{a}: the `runtimeLean` linter records the path {p}, but this test \
        finds {found}"
  for e in exceptions do
    let (via, c) := (leanVia g e).run cache
    cache := c
    if via.isNone then
      errs := errs.push m!"{e} does not need Lean at runtime: remove it from `exceptions`"
  unless errs.isEmpty do
    throwError m!"{errs.size} imports put the Lean compiler in the runtime closure of \
      Mathlib modules. Use `meta import` for them:\n" ++
      MessageData.joinSep (errs.toList.take 100) "\n"

#eval check

end MathlibTest.RuntimeLean
