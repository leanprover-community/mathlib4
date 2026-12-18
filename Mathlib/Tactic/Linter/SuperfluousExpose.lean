/-
Copyright (c) 2026 Marcelo Lynch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcelo Lynch
-/
module

public meta import Lean.Elab.Command
public import Batteries.Linter.Basic
public import Lean.Elab.Command
-- Import `Mathlib.Init`, not the header linter directly, to ensure that this
-- file has a valid copyright header and module docstring.
public import Mathlib.Init  -- shake: keep

/-!
# Superfluous-expose linter

This linter is the dual of `privateModule`. It reports each `@[expose] public section` where no
declaration benefits from exposure, and it suggests that you remove the `@[expose]` modifier.
If the section contains an `@[no_expose] def`, also remove the redundant `@[no_expose]`.

## What the section modifier controls

The `@[expose]` modifier of a section exposes the bodies of the `def` declarations of the section.
Lean settles the exposure of every other body without the modifier:

* Lean exposes the body of an `abbrev`, of an `instance` of non-propositional type, and of a
  structure projection in every public section.
* Lean hides the body of a theorem, of an `opaque` or `partial def`, of a private declaration, and
  of an `instance` of propositional type in every public section.
* Lean also hides the body of an `@[no_expose] def`, of a `meta def` outside a `meta` section, and
  of the parser descriptor that `notation` or `syntax` generates.
* An inductive type, its constructors and its recursors have no body.

A `def` that carries the `@[instance]` attribute is a `def`: the modifier controls its body.

## Classification

A declaration benefits from exposure when two conditions hold: its body is exposed when the
linter sees it (`Lean.Environment.hasExposedBody`), and Lean would hide that body without the
section modifier. The second condition fails for an `abbrev`, for an `instance`, and for a
structure projection. The linter also skips the implementation of a
`partial def` and the auxiliary declarations of a new inductive type. It only uses
`Lean.Environment.isAutoDecl` under a new inductive type, since even a hand-written definition
such as `proof_count` can pass that test.

Every other exposed `def` counts as one that benefits. The linter stays silent when in doubt.

## Implementation notes

The linter is a stateful linter (`Lean.Elab.Command.registerStatefulLinter`) and keeps state
across commands. It starts tracking a region at an explicit `@[expose]` section header in a
public scope. Nested scopes inherit the attribute. The region ends when the attribute goes
out of scope or the file ends. The linter ignores an inherited attribute on a plain `public section`
because removing the attribute from an outer section could affect other declarations.

After each command inside a region, the linter classifies the constants that the command added to
the environment. The classification runs while the scopes of the command are active, because
`Lean.Meta.isInstanceCore` sees a `scoped instance` or a `local instance` only then. It also reads
the kind of the command, for the `abbrev` and `instance` exemptions. One constant that benefits
settles the verdict of the region, and the scan stops.

When a region closes and no constant in it benefits, the linter reports the region at its section
header. A file with several expose sections gets one verdict per section. Enable
`linter.superfluousExpose` before the section starts. Disabling it discards the current region.

## Known false negatives

The linter can miss a redundant modifier in these cases.

* Meta-code defs, for example a hand-written `def` of type `Simproc` or `TacticM Unit`. Lean runs
  such a def through its compiled code, but the modifier does expose its body.
* Nested expose sections. An `@[expose] public section` inside another one extends the same
  region, so the linter cannot report the inner, redundant modifier separately.
* Declarations behind a macro or in a `mutual` block. The kind of such a command is not that of an
  `abbrev` or `instance` command, so neither exemption applies to the constants it creates.
-/

meta section

open Lean Elab Command Linter

namespace Mathlib.Linter

/-- The `superfluousExpose` linter detects each `@[expose] public section` where no declaration
benefits from exposure, that is, where no body must be visible downstream. It suggests that you
remove the `@[expose]` modifier. -/
public register_option linter.superfluousExpose : Bool := {
  defValue := false
  descr := "Enable the `superfluousExpose` linter, which detects sections \
    where `@[expose] public section` is superfluous."
}

/-- The kind of the command `stx`, seen through `set_option … in`, `open … in` and similar
wrappers. For a declaration, this is the kind of the declaration itself, for example
``Parser.Command.abbrev`` or ``Parser.Command.instance``. -/
private partial def commandKind (stx : Syntax) : Name :=
  if stx.isOfKind ``Parser.Command.in then commandKind stx[2]
  else if stx.isOfKind ``Parser.Command.declaration then stx[1].getKind
  else stx.getKind

/-- The commands that declare instances through the `instance` elaborator: the `instance` command,
the `deriving instance` command, and the `inductive`, `class inductive` and `structure`
declarations, whose `deriving` clauses produce instances. Lean exposes the body of such an
instance in every public section. -/
private def instanceCommandKinds : List Name :=
  [``Parser.Command.instance, ``Parser.Command.deriving, ``Parser.Command.inductive,
    ``Parser.Command.classInductive, ``Parser.Command.structure]

/-- Does the name lie under an inductive type that this command introduced? -/
private def underNewInductive (env : Environment) (seen : PHashMap Name ConstantInfo) :
    Name → Bool
  | .anonymous => false
  | .str p _ | .num p _ =>
    (!seen.contains p && env.constants.map₂.find? p matches some (.inductInfo _)) ||
      underNewInductive env seen p

/-- Check the constants while the scopes of their command are active. A name alone does not
identify an auxiliary declaration. For example, `isAutoDecl` accepts every name in a namespace
that starts with `proof_`, including the helper produced by `deriving DecidableEq`. -/
private def benefitsFromExposure (env : Environment) (seen : PHashMap Name ConstantInfo)
    (info : ConstantInfo) (cmdKind : Name) : Bool :=
  let name := info.name
  info matches .defnInfo _
  -- The compiler also emits an implementation for a `partial def`.
  && !info.isPartial
  && env.hasExposedBody name
  && cmdKind != ``Parser.Command.abbrev
  -- An `@[instance] def` is still a `def`, so also check the command kind.
  && !(cmdKind ∈ instanceCommandKinds && Lean.Meta.isInstanceCore env name)
  && (env.getProjectionFnInfo? name).isNone
  && !(underNewInductive env seen name && env.isAutoDecl name)

/-- An open exposed region: a maximal run of commands whose scope is public and carries
`@[expose]`. -/
private structure ExposeRegion where
  /-- The section header. -/
  ref : Syntax
  /-- The persistent map of local constants after the preceding command. -/
  seen : PHashMap Name ConstantInfo
  /-- Stop classifying as soon as one declaration needs the modifier. -/
  someDeclBenefits : Bool := false

/-- Classify just the constants added by this command. -/
private def ExposeRegion.classifyNew (r : ExposeRegion) (env : Environment) (stx : Syntax) :
    ExposeRegion := Id.run do
  if r.someDeclBenefits then return r
  let cmdKind := commandKind stx
  let current := env.constants.map₂
  for (n, info) in current do
    if !r.seen.contains n && benefitsFromExposure env r.seen info cmdKind then
      return { r with someDeclBenefits := true }
  return { r with seen := current }

/-- Logs the warning for a closed region at its section header. Stays silent when a constant of
the region benefits from exposure. -/
private def ExposeRegion.report (r : ExposeRegion) : CommandElabM Unit := do
  if r.someDeclBenefits then return
  logLint linter.superfluousExpose r.ref
    "This `@[expose] public section` contains no declaration that benefits \
    from exposure. You can safely remove the `@[expose]` modifier: it \
    only changes the bodies of `def` declarations, and no `def` here needs \
    its body downstream."

initialize
  _ ← registerStatefulLinter (τ := Unit) (init := none (α := ExposeRegion))
    (post := fun stx region? _ _ _ => do
      unless getLinterValue linter.superfluousExpose (← getLinterOptions) do return none
      let env ← getEnv
      -- Only a module file has `public section`s.
      unless env.header.isModule do return none
      let sc ← getScope
      if let some r := region? then
        let r := r.classifyNew env stx
        if Parser.isTerminalCommand stx ||
            !sc.attrs.any (· matches `(Parser.Term.attrInstance| expose)) then
          r.report
          return none
        return some r
      -- Enabling the linter mid-section must not start a check halfway through the section.
      unless sc.isPublic && stx matches `(Parser.Command.section|
          @[expose] $[public]? $[noncomputable]? $[meta]? section $[$_]?) do
        return none
      return some { ref := stx, seen := env.constants.map₂ })

end Mathlib.Linter
