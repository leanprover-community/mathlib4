/-
Copyright (c) 2026 Felix Pernegger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Pernegger
-/
module

public meta import Batteries.Tactic.Alias -- for the syntax of `alias`
public meta import Lean.DocString.Syntax
public meta import Lean.Elab.InfoTree.Util
public meta import Lean.Linter.Basic
public meta import Lean.Linter.Deprecated
public meta import Lean.OriginalConstKind
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep

/-!
# The `going_private` attribute

Making a public declaration `private` removes it for everyone who uses it from another module.
The `@[deprecated]` attribute does not fit this situation, since the declaration can still be used
in the module that declares it.

Instead, `@[going_private (since := "YYYY-MM-DD")]` announces that a declaration is going to be made
`private`. Until then it stays public, and the `goingPrivate` linter warns about the uses that would
break if it were already private.

## Implementation notes

A private declaration is only accessible from the private scope of the module that declares it, and
of the modules that import this module with `import all`. The linter reads off the scope of a use
from the environment in the info tree. Tactic proofs are elaborated in the private scope even if
they occur in the public scope, but the info tree does not record this, so we check for them
separately.

For performance reasons, we only look at the info trees if the last component of the name of a
tagged declaration occurs in the syntax of the command.

Some uses are treated specially:
* Tagged declarations are linted as if they were private, so that a definition can be tagged
  together with the lemmas about it.
* Deprecated declarations are not linted, since they are going to be removed. However, the
  replacement that is named in a `@[deprecated]` attribute is linted.
* The binders of a `variable` command are elaborated again for every later declaration. We only
  warn once, at the `variable` command.

## Limitations

The linter only sees the names that are written in the source, and only considers the tagged
declarations themselves. In particular, there is no warning if
* a tagged declaration is used by a tactic like `simp` or by instance synthesis without being named,
  or if it only occurs in an inferred type;
* the use is hidden behind a macro or notation (the command declaring it is not linted either), or
  in the configuration of some tactics, like `aesop (add norm simp foo)`;
* the use is in the default proof of an argument or a structure field, like
  `(h : p := by simp [foo])`;
* the used declaration was generated from a tagged one, for example by `@[simps]`, `@[ext]` or
  `where` (such a declaration can be tagged separately);
* a `variable` command outside of a `public section` uses a tagged declaration, and a public
  declaration uses the variable;
* the use comes before a separate `attribute [going_private (since := "YYYY-MM-DD")] foo`.

Conversely, there is a warning in the few places in the public scope where Lean allows private
names, such as double-backtick name literals, `@[inherit_doc foo]` and the types of private
structure fields.

## TODO

* Extend the automation removing old deprecations, so that it turns the declarations that have been
  tagged for long enough into private ones.
-/

open Lean Elab

namespace Mathlib.Tactic.Linter

public meta section

/-- Warn about uses of `@[going_private]` declarations that would break if they were already
private. -/
register_option linter.goingPrivate : Bool := {
  -- Note: unlike style linters which are turned on in `Mathlib.Init`, we make this true
  -- everywhere so that downstream libraries get the warnings as well.
  defValue := true
  descr := "warn about uses of `@[going_private]` declarations that would not be possible if the \
    declaration were private."
}

namespace GoingPrivate

/-- The data attached to a declaration by the `@[going_private]` attribute. -/
structure Entry where
  /-- An optional message for the users of the declaration, e.g. what to use instead. -/
  text? : Option String
  /-- The date when the attribute was added. -/
  since : String
  deriving Inhabited

/-- The state of the extension `goingPrivateExt`. -/
structure State where
  /-- All tagged declarations. -/
  tagged : NameMap Entry := {}
  /-- The last components of the names of all tagged declarations. -/
  lastComponents : Std.HashSet String := {}
  deriving Inhabited

/-- Add a tagged declaration to the state. -/
def State.insert (s : State) (e : Name × Entry) : State where
  tagged := s.tagged.insert e.1 e.2
  lastComponents := if let .str _ c := e.1 then s.lastComponents.insert c else s.lastComponents

/-- The extension storing all declarations that are tagged with `@[going_private]`. -/
initialize goingPrivateExt : SimplePersistentEnvExtension (Name × Entry) State ←
  registerSimplePersistentEnvExtension {
    addEntryFn := State.insert
    addImportedFn := mkStateFromImportedEntries State.insert {}
  }

/--
`@[going_private (since := "YYYY-MM-DD")]` announces that a public theorem or definition is going to
be made `private`. The date is the day on which the attribute is added. The declaration can be used
as before, but there is a warning where it is used by name in a place where it would not be
accessible if it were private. The declaring module and the modules importing it with `import all`
can continue to use it in their private scope.

There is no warning if the declaration is used without being named, for example by `simp` or by
instance synthesis.

Use `@[going_private "message" (since := "YYYY-MM-DD")]` to add a message to the warning, for
example to suggest a public replacement.
-/
syntax (name := going_private) "going_private" (ppSpace str)? " (" &"since" " := " str ")" : attr

@[inherit_doc going_private]
initialize registerBuiltinAttribute {
  name := `going_private
  descr := "announce that a public declaration is going to be made private"
  add := fun decl stx kind ↦ do
    let `(attr| going_private $[$text?]? (since := $since)) := stx | throwUnsupportedSyntax
    unless kind == .global do throwAttrMustBeGlobal `going_private kind
    if isPrivateName decl then
      throwError "Invalid `[going_private]` attribute: `{.ofConstName decl}` is already private"
    if (← getEnv).isImportedConst decl then throwAttrDeclInImportedModule `going_private decl
    -- We cannot use `getConstInfo` here: it would wait for the proof of a theorem. Moreover, in the
    -- public scope, it returns an axiom if the declaration is not exposed.
    unless getOriginalConstKind? (← getEnv) decl matches some .thm | some .defn | some .opaque do
      throwError "Invalid `[going_private]` attribute: `{.ofConstName decl}` is neither a theorem \
        nor a definition"
    modifyEnv (goingPrivateExt.addEntry ·
      (decl, { text? := text?.map (·.getString), since := since.getString }))
}

/-- A quick check if the syntax of a command might contain a use of a tagged declaration. This is
faster than traversing the info trees. -/
def State.mightBeUsedIn (s : State) (stx : Syntax) : Bool :=
  (stx.find? fun
    | .ident _ _ n _ => n.anyS s.lastComponents.contains
    -- Code in Verso docstrings, as in ``{name}`foo` ``.
    | .node _ ``Doc.Parser.versoCodeLine #[.atom _ code] =>
      code.splitToList (!isIdRest ·) |>.any s.lastComponents.contains
    | _ => false).isSome

/-- A use of a tagged declaration. -/
structure Use where
  /-- The name of the tagged declaration. -/
  name : Name
  /-- The entry of the tagged declaration. -/
  entry : Entry
  /-- The syntax of the use. -/
  stx : Syntax
  /-- The context of the use. -/
  ctx : ContextInfo

/-- Collect all uses of tagged declarations that are written by the user in an info tree. -/
def State.collectUses (s : State) (env : Environment) (t : InfoTree) : Array Use :=
  t.foldInfo (init := #[]) fun ctx info uses ↦ Id.run do
    let .ofTermInfo { stx, expr, isBinder := false, .. } := info | return uses
    -- Only consider the syntax of the name itself, and not e.g. `(foo)`. The last two kinds are for
    -- the `foo` in `(x).foo` and for `.foo`.
    unless stx.isIdent || stx.isOfKind Parser.Term.identProjKind ||
      stx.isOfKind ``Parser.Term.dotIdent do return uses
    let .const n _ := expr | return uses
    -- An automatically generated lemma such as `foo.eq_1` counts as a use of `foo`.
    let name := if s.tagged.contains n then n else n.getPrefix
    let some entry := s.tagged.find? name | return uses
    unless (name == n || isReservedName env n) && stx.getHeadInfo matches .original .. do
      return uses
    return uses.push { name, entry, stx, ctx }

/-- Does the syntax of the use lie in `stx`? -/
def Use.isIn (use : Use) (stx : Syntax) : Bool :=
  use.stx.getPos?.any fun pos ↦ stx.getRange?.any (·.contains pos)

/-- Is the use in a block of tactics whose goals are all propositions? If so, Lean elaborates it in
the private scope. There can be several goals in a `where finally` block. -/
def Use.isInTacticProof (use : Use) (t : InfoTree) : IO Bool :=
  t.foldInfoM (init := false) fun ctx info found ↦ do
    let .ofTacticInfo i := info | return found
    let blockKinds := [``Parser.Term.byTactic, ``Parser.Term.whereFinally,
      ``Parser.Termination.decreasingBy]
    -- Lean inserts a `by` block for an omitted argument or field with a default proof. This block
    -- can have the position of the surrounding syntax, so we only consider syntax from the source.
    unless !found && blockKinds.contains i.stx.getKind &&
      (i.stx.find? fun s ↦ s.getHeadInfo matches .original .. && use.isIn s).isSome do return found
    { ctx with mctx := i.mctxBefore }.runMetaM {} <| i.goalsBefore.allM fun (g : MVarId) ↦
      g.withContext do Meta.isProp (← g.getType)

/-- Would this use in the command `cmd` with info tree `t` still be possible if the used declaration
were private? -/
def Use.isAllowed (use : Use) (state : State) (cmd : Syntax) (t : InfoTree) :
    Command.CommandElabM Bool := do
  let env ← getEnv
  let cmdHas (p : Syntax → Bool) : Bool := (cmd.find? p).isSome
  let parentIs (p : Name → Bool) : Bool := use.ctx.parentDecl?.any p
  let isReplacement := cmdHas fun s ↦ s.isOfKind ``Lean.deprecated && use.isIn s
  if !isReplacement && parentIs (Linter.isDeprecated env) then return true
  -- This mirrors `Lean.isInaccessiblePrivateName`.
  if let some idx := env.getModuleIdxFor? use.name then
    unless env.header.isModule && env.header.modules[idx]?.any (·.importAll) do return false
  if parentIs state.tagged.contains then return true
  -- A replacement has to be accessible wherever the deprecated declaration is.
  if isReplacement then return parentIs isPrivateName
  -- Docstrings are elaborated in the private scope.
  if cmdHas fun s ↦ s.isOfKind ``Parser.Command.docComment && use.isIn s then return true
  if cmdHas fun s ↦ s.isOfKind ``Batteries.Tactic.Alias.alias ||
      s.isOfKind ``Batteries.Tactic.Alias.aliasLR then
    -- The alias itself is private, or is going to be.
    if cmdHas fun s ↦ s.isOfKind ``Parser.Command.private || s.isOfKind ``going_private then
      return true
    -- A public theorem can be an alias of a private one, unless it is deprecated in favor of it.
    if wasOriginallyTheorem env use.name &&
        !cmdHas (fun s ↦ s.isOfKind ``Lean.deprecated && s[1].isNone) then
      return true
  -- A `variable` command is elaborated in the private scope, but the later declarations using the
  -- variables are not.
  if cmd.isOfKind ``Parser.Command.variable then
    return !(env.header.isModule && (← Command.getScope).isPublic)
  return !use.ctx.env.isExporting || (← use.isInTacticProof t)

end GoingPrivate

open GoingPrivate

@[inherit_doc linter.goingPrivate]
def goingPrivateLinter : Linter where
  run stx := do
    let env ← getEnv
    let state := goingPrivateExt.getState env
    if state.tagged.isEmpty || !state.mightBeUsedIn stx then return
    -- The same syntax can be elaborated several times, but we only want to warn once.
    let mut warned : Std.HashSet (Name × Option String.Pos.Raw) := {}
    for t in ← getInfoTrees do
      for use in state.collectUses env t do
        let key := (use.name, use.stx.getPos?)
        -- Skip the variables from earlier `variable` commands, which have been linted there.
        if warned.contains key || !use.isIn stx then continue
        -- Use the options at the use, so that `set_option ... in` works for commands and terms.
        unless Linter.getLinterValue linter.goingPrivate (← use.ctx.options.toLinterOptions) do
          continue
        if ← use.isAllowed state stx t then continue
        warned := warned.insert key
        let text := use.entry.text?.elim "" (": " ++ ·)
        Linter.logLint linter.goingPrivate use.stx
          m!"`{.ofConstName use.name}` is going to be made private (announced on \
            {use.entry.since}), and will not be accessible here{text}"

initialize addLinter goingPrivateLinter

end

end Mathlib.Tactic.Linter
