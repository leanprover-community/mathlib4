/-
Copyright (c) 2026 Robin Carlier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Carlier
-/
module

public meta import Lean.Elab.ConfigEval
public meta import Mathlib.Util.AddRelatedDecl

/-!
# The `nonempty` attribute

When adding the `[nonempty]` attribute to a definition of type `α`,
a declaration of type `Nonempty α` is automatically generated and is
registered as an instance.

This can be used to make available to the typeclass system facts that
derive from the mere existence of an object of type `α` without making
`α` a class.

For instance, given a functor `F : C ⥤ D` between categories,
the data of some fully faithful structure `ffStruct : F.FullyFaithful` on `F`
allows one to derive `F.Full` and `F.Faithful`. However, this fact
cannot be directly made available to typeclass synthesis, as the
`FullyFaithful` structure is not a class (to avoid potential diamonds with
such data-carrying classes).
To avoid following every `FullyFaithful` declaration by two instance declarations,
one can tag such declaration with `@[nonempty]` so that, when combined with
instances of the form
```
instance {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [Nonempty F.FullyFaithful] :
    F.Full := …

instance {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [Nonempty F.FullyFaithful] :
    F.Faithful := …
```
instances can be synthesized for `F.Full` and `F.Faithful`.

Options may be given in any order:
- `@[nonempty (name := foo)]` names the resulting instance `foo`.
- `@[nonempty (priority := 123)]` gives the resulting instance a priority of `123`
  (named priorities such as `low`, `mid`, `high` are also supported).
- `@[nonempty -inst]` does not register the instance.
- If the attribute is made `local` or `scoped`, the same modifier is applied to the resulting
  instance.
-/

public meta section

open Lean Meta Elab Tactic

namespace Mathlib.Tactic.NonemptyAttr

/-- The configuration options for the `nonempty` attribute. -/
structure Config where
  /-- If true, register the generated `Nonempty _` declaration as an instance. -/
  inst : Bool := true
  /-- Priority of the generated instance. -/
  priority : Nat := eval_prio default
  /-- Optional manual name for the generated declaration. -/
  name : Option Name := none

/-- Syntax for `(priority := ...)` inside `@[nonempty ...]`. -/
syntax nonemptyConfigPrioItem := atomic(" (" &"priority" " := ") prio ")"

/-- Syntax for `(name := ...)` inside `@[nonempty ...]`. -/
syntax nonemptyConfigNameItem := atomic(" (" &"name" " := ") ident ")"

/-- Configuration items for the `nonempty` attribute. -/
syntax nonemptyConfigItem :=
  nonemptyConfigPrioItem <|> nonemptyConfigNameItem <|> Parser.Term.configItem

/-- Configuration options for the `nonempty` attribute. -/
syntax nonemptyConfig := many(nonemptyConfigItem)

/-- Function elaborating `NonemptyAttr.Config`. -/
declare_core_config_elab elabNonemptyConfig Config where
  option priority := fun cfg item => do
    item.addConstInfo ``Config.priority
    match item.ref with
    | `(nonemptyConfigPrioItem| (priority := $p:prio)) =>
      return { cfg with priority := ← liftMacroM <| evalPrio p }
    | _ =>
      let prio ← ConfigEval.evalTermOrExprWithElab ⟨item.value⟩
      return { cfg with priority := prio }
  option name := fun cfg item => do
    item.addConstInfo ``Config.name
    match item.ref with
    | `(nonemptyConfigNameItem| (name := $q:ident)) =>
      return { cfg with name := some q.getId }
    | _ =>
      let name ← ConfigEval.evalTermOrExprWithElab ⟨item.value⟩
      return { cfg with name := name }

/-- When adding the `[nonempty]` attribute to a definition of type `α`,
a declaration of type `Nonempty α` is automatically generated and is
registered as an instance.

This can be used to make available to the typeclass system facts that
derive from the mere existence of an object of type `α` without making
`α` a class.

For instance, given a functor `F : C ⥤ D` between categories,
the data of some fully faithful structure `ffStruct : F.FullyFaithful` on `F`
allows one to obtain `F.Full` and `F.Faithful`. However, this fact
cannot be directly made available to typeclass synthesis, as the
`FullyFaithful` structure is not a class (to avoid potential diamonds with
such data-carrying classes).
To avoid following every single `FullyFaithful` declaration by two instance declarations,
one can tag such declarations with `@[nonempty]` so that, when combined with
instances of the form
```
instance {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [Nonempty F.FullyFaithful] :
    F.Full := …

instance {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [Nonempty F.FullyFaithful] :
    F.Faithful := …
```
instances can be synthesized for `F.Full` and `F.Faithful`.

Options may be given in any order:
- `@[nonempty (name := foo)]` names the resulting instance `foo`.
- `@[nonempty (priority := 123)]` gives the resulting instance a priority of `123`
  (named priorities such as `low`, `mid`, `high` are also supported).
- `@[nonempty -inst]` does not register the instance.
- If the attribute is made `local` or `scoped`, the same modifier is applied to the resulting
  instance.
-/
syntax (name := nonempty) "nonempty" nonemptyConfig : attr

initialize registerBuiltinAttribute {
  name := `nonempty
  descr := "Add an instance of type `Nonempty α` when tagging a declaration of type `α`"
  applicationTime := .afterCompilation
  add := fun src ref kind => match ref with
  | `(attr| nonempty $c:nonemptyConfig) => do
    let cfg ← elabNonemptyConfig c
    let tgt? : Option Name ← cfg.name.mapM fun name => do
      let currNs ← getCurrNamespace
      let fullName :=
        if rootNamespace.isPrefixOf name then removeRoot name else currNs ++ name
      let env ← getEnv
      return if isPrivateName src then mkPrivateName env fullName else fullName
    MetaM.run' do
      addRelatedDecl src tgt? ref (inst := cfg.inst) (prio := cfg.priority)
        (kind := kind) (hoverInfo := true)
        (construct := fun value levels => do
          let newValue ← mapForallTelescope (mkAppM ``Nonempty.intro #[·]) value
          pure (newValue, levels))
  | _ => throwUnsupportedSyntax }

end Mathlib.Tactic.NonemptyAttr

end
