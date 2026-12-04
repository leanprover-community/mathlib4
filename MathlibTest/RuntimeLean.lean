import Mathlib

/-!
# Non-tactic modules do not load the Lean compiler at runtime

A module whose runtime import closure (the modules reachable through imports that are not
`meta`) contains a `Lean.*` module initializes the whole Lean compiler when it is initialized.
An executable that uses a computable definition from such a module then links most of the
compiler, and is more than 100 MB instead of a few MB.

Non-tactic modules (Mathlib modules outside the tactic, metaprogramming and tooling
directories, see `mayUseLeanAtRuntime`) must therefore import tactics and other
metaprogramming files with `meta import`, which still makes their declarations available, but
does not put their code in the runtime closure.

This test is not a `module`, so that `import Mathlib` loads every module that is reachable by
any import, with the import headers of each module. It checks every non-tactic module.

If this test fails in your PR, change the reported import to a `meta import`. If a definition
in the file needs a declaration from the imported file at runtime, also add an ordinary import
of the module that contains that declaration (Lean suggests one).
-/

open Lean

namespace MathlibTest.RuntimeLean

/-- Modules outside the tactic directories that need Lean at runtime. -/
def exceptions : List Name := [
  -- Defines instances on `Lean.Expr` for use in tactics.
  `Mathlib.Algebra.Expr]

/-- Mathlib modules that may have a `Lean.*` module in their runtime import closure: tactics,
metaprogramming and tooling, and `Mathlib` itself. -/
def mayUseLeanAtRuntime (n : Name) : Bool :=
  n == `Mathlib ||
    [`Mathlib.Tactic, `Mathlib.Util, `Mathlib.Lean, `Mathlib.Testing].any (·.isPrefixOf n) ||
    exceptions.contains n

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

/-- Checks that no non-tactic module has a `Lean.*` module in its runtime closure. -/
def check : CoreM Unit := do
  let env ← getEnv
  let g := runtimeImports env
  let mut cache := {}
  let mut errs : Array MessageData := #[]
  for a in env.header.moduleNames do
    unless a.getRoot == `Mathlib && !mayUseLeanAtRuntime a do continue
    for b in g.getD a #[] do
      -- Paths to Lean leave the non-tactic modules at an import like this one.
      unless b.getRoot != `Mathlib || mayUseLeanAtRuntime b do continue
      let (via, c) := (leanVia g b).run cache
      cache := c
      if via.isSome then
        let path := " → ".intercalate (pathToLean cache b |>.map toString)
        errs := errs.push m!"{a}: `import {b}` ({path})"
  for e in exceptions do
    let (via, c) := (leanVia g e).run cache
    cache := c
    if via.isNone then
      errs := errs.push m!"{e} does not need Lean at runtime: remove it from `exceptions`"
  unless errs.isEmpty do
    throwError m!"{errs.size} imports put the Lean compiler in the runtime closure of \
      non-tactic modules. Use `meta import` for them:\n" ++
      MessageData.joinSep (errs.toList.take 100) "\n"

#eval check

end MathlibTest.RuntimeLean
