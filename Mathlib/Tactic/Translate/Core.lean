/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Yury Kudryashov, Floris van Doorn, Jon Eugster, Bryan Gin-ge Chen,
Jovan Gerbscheid
-/
module

public meta import Lean.Compiler.NoncomputableAttr
public meta import Lean.Elab.App
public meta import Lean.Meta.CoeAttr
public meta import Lean.Meta.Tactic.Ext
public meta import Lean.Meta.Tactic.Rfl
public meta import Lean.Meta.Tactic.Symm
public meta import Mathlib.Lean.Meta.Simp
public meta import Mathlib.Lean.Name
public import Batteries.Tactic.Trans
public import Mathlib.Tactic.Eqns
public import Mathlib.Tactic.Translate.Attributes
public import Mathlib.Tactic.Translate.Expr

/-!
# The translation attribute.

Implementation of the translation attribute. This is used for `@[to_additive]` and `@[to_dual]`.
See the docstring of `to_additive` for more information.
-/

public meta section

open Lean Meta Elab Command Std

namespace Mathlib.Tactic.Translate
open Translate -- currently needed to enable projection notation

/-- `(attr := ...)` applies the given attributes to the original and the translated declaration.
In the case of `to_additive`, we may want to apply it multiple times,
(such as in `a ^ n` -> `n • a` -> `n +ᵥ a`). In this case, you should use the syntax
`to_additive (attr := some_other_attr, to_additive)`, which will apply `some_other_attr` to all
three generated declarations.
-/
syntax attrOption := &"attr" " := " Parser.Term.attrInstance,*

syntax reorderOption := &"reorder" " := " translateReorder
attribute [inherit_doc reorder] reorderOption

syntax omitOption := &"omit" " := " translateOmission
attribute [inherit_doc «omit»] omitOption

/--
the `(relevant_arg := ...)` option tells which argument to look at to determine whether to
translate this constant. This is inferred automatically,
but it can also be overwritten using this syntax.

If there are multiple possible arguments, we typically tag the first one.
If this argument contains a fixed type, this declaration will not be translated.
See the Heuristics section of the `to_additive` doc-string for more details.

When it cannot be inferred automatically, it is presumed that the first argument is relevant.

Use `(relevant_arg := _)` to indicate that there is no relevant argument.

Implementation note: we only allow exactly 1 relevant argument, even though some declarations
(like `Prod.instGroup`) have multiple relevant arguments.
The reason is that whether we translate a declaration is an all-or-nothing decision, and
we will not be able to translate declarations that (e.g.) talk about multiplication on `ℕ × α`
anyway.
-/

syntax relevantArgOption := &"relevant_arg" " := " hole <|> ident <|> num
/--
`(dont_translate := ...)` takes a list of type variables (separated by spaces) that should not be
considered for translation. For example in

```
lemma foo {α β : Type} [Group α] [Group β] (a : α) (b : β) : a * a⁻¹ = 1 ↔ b * b⁻¹ = 1
```

we can choose to only translate `α` by writing `to_additive (dont_translate := β)`.
-/

syntax dontTranslateOption := &"dont_translate" " := " (ident <|> num)+

syntax renameRule := ident (" → " <|> " ↔ ") ident

attribute [nolint docBlame] renameRule

/--
The `(rename := ...)` option takes a comma-separated list of rename rules of the form
`oldName → newName` specifying the argument names of the translated constant. The syntax
`firstName ↔ secondName` can also be used for swapping two argument names.
-/
syntax renameOption := &"rename" " := " renameRule,+

syntax bracketedOption := "(" attrOption <|> reorderOption <|> omitOption <|>
  relevantArgOption <|> dontTranslateOption <|> renameOption ")"

/-- A hint about the translated declaration

* `existing` indicates that the translated form of the declaration is a pre-existing declaration.
  This is useful when the value cannot be translated, either because of a limitation in the
  translation heuristics, or because the value/proof is genuinely different.

* `self` indicates that the declaration translates to itself, up to some reordering of arguments.
  If no arguments are reordered then the attribute is redundant, which the `translate.redundant`
  linter will warn about.

* `none` indicates that the translated declaration should not get a user-facing name,
  instead being named like an auxiliary declaration. This is particularly useful for `to_dual` when
  using the `reassoc` attribute, because the dual of a right associated term is left associated,
  but we only want user-facing lemmas with right associated terms.
-/
syntax translationHint := (ppSpace (&"existing" <|> &"self" <|> &"none"))?

syntax attrArgs :=
  translationHint (ppSpace bracketedOption)* (ppSpace ident)? (ppSpace docComment)?

-- We omit a doc-string on these syntaxes to instead show the `to_additive` or `to_dual` doc-string
attribute [nolint docBlame] attrArgs bracketedOption

initialize registerTraceClass `translate
initialize registerTraceClass `translate_detail

/-- Linter, mostly used by translate attributes, that checks that the source declaration doesn't
have certain attributes -/
register_option linter.existingAttributeWarning : Bool := {
  defValue := true
  descr := "Linter, mostly used by translate attributes, that checks that the source declaration \
    doesn't have certain attributes" }

/-- Linter used by translate attributes that checks if the given declaration name is
    equal to the automatically generated name -/
register_option linter.translate.generateName : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the given declaration name is \
    equal to the automatically generated name" }

/-- Linter to check whether the user correctly specified that the translated declaration already
exists -/
register_option linter.translate.existing : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks whether the user correctly specified
    that the translated declaration already exists" }

/-- Linter used by translate attributes that checks if the given reorder is
    equal to the automatically generated name -/
register_option linter.translate.reorder : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the given reorder is \
    equal to the automatically generated one" }

/-- Linter used by translate attributes that checks if the `relevant_arg` is
automatically generated. -/
register_option linter.translate.relevantArg : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the relevant_arg is \
    automatically generated" }

/-- Linter used by translate attributes that checks if the attribute was already applied -/
register_option linter.translate.overwrite : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the attribute was already applied" }

/-- Linter used by translate attributes that checks if the attribute is redundant -/
register_option linter.translate.redundant : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the attribute is redundant" }

/-- Linter used by translate attributes that warns when a translation was not added
because of being invalid. -/
register_option linter.translate.warnInvalid : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that warns when a translation was not added
    because of being invalid." }

/-- Linter used by translate attributes that checks if the given declaration name is
    equal to the automatically generated name -/
@[deprecated linter.translate.generateName (since := "2026-10-12")]
register_option linter.translateGenerateName : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the given declaration name is \
    equal to the automatically generated name" }

/-- Linter to check whether the user correctly specified that the translated declaration already
exists -/
@[deprecated linter.translate.existing (since := "2026-10-12")]
register_option linter.translateExisting : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks whether the user correctly specified
    that the translated declaration already exists" }

/-- Linter used by translate attributes that checks if the given reorder is
    equal to the automatically generated name -/
    @[deprecated linter.translate.reorder (since := "2026-10-12")]
register_option linter.translateReorder : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the given reorder is \
    equal to the automatically generated one" }

/-- Linter used by translate attributes that checks if the `relevant_arg` is
automatically generated. -/
@[deprecated linter.translate.relevantArg (since := "2026-10-12")]
register_option linter.translateRelevantArg : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the relevant_arg is \
    automatically generated" }

/-- Linter used by translate attributes that checks if the attribute was already applied -/
@[deprecated linter.translate.overwrite (since := "2026-10-12")]
register_option linter.translateOverwrite : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the attribute was already applied" }

/-- Linter used by translate attributes that checks if the attribute is redundant -/
@[deprecated linter.translate.redundant (since := "2026-10-12")]
register_option linter.translateRedundant : Bool := {
  defValue := true
  descr := "Linter used by translate attributes that checks if the attribute is redundant" }

/-- Add a translation to the translations map. If the translation attribute is dual,
also add the reverse translation, but don't do this when `unfold := true`,
because then `tgt` is an implementation detail. -/
def insertTranslation (t : TranslateData) (src tgt : Name) (reorder : Reorder)
    (omitted : Omission) (relevantArg : RelevantArg) (allowDuplicate unfold := false) :
    CoreM Unit := do
  insertTranslationAux src { translation := tgt, reorder, omitted, relevantArg, unfold }
  trace[translate] "Adding `{.ofConstName src}` {ite t.isDual "↔" "↦"} `{.ofConstName tgt}`\
    {if reorder.reorder.isEmpty then "" else s!" (reorder := {reorder.reorder})"} \
    {if omitted.omission.isEmpty then "" else s!" (omit := {omitted.omission})"} \
    (relevant_arg := {relevantArg})"
  if t.isDual && src != tgt && !unfold then
    /- In practice, `relevantArg` does not overlap with `reorder` for dual translations,
    so we don't bother applying the permutation to `relevantArg`. -/
    -- XXX: currently, this error branch is not tested at all
    if !omitted.omission.isEmpty then
      throwError "you cannot dualise declarations and omit arguments at the same time"
    insertTranslationAux tgt {
      translation := src, reorder := reorder.reverse, relevantArg }
where
  /-- Insert only one direction of a translation. -/
  insertTranslationAux (src : Name) (info : TranslationInfo) : CoreM Unit := do
    if let some info' := findTranslation? (← getEnv) t src then
      unless allowDuplicate && info'.translation == info.translation do
        Linter.logLintIf linter.translate.overwrite (← getRef)
          m!"`{.ofConstName src}` was already translated to `{.ofConstName info'.translation}` \
          instead of `{.ofConstName info.translation}`.\n\
          Unless the original translation was wrong, please remove this `{t.attrName}` attribute."
    modifyEnv (t.translations.addEntry · (src, info))

/-- `Config` is the type of the arguments that can be provided to `to_additive`. -/
structure Config : Type where
  /-- View the trace of the translation procedure.
  Equivalent to `set_option trace.translate true`. -/
  trace : Bool := false
  /-- The given name of the target: an anonymous name means no explicit name was provided,
  and the translate tactic auto-generates a name instead -/
  target : Name := Name.anonymous
  /-- An optional doc string. -/
  doc : Option (TSyntax ``Lean.Parser.Command.docComment) := .none
  /-- The arguments that should be reordered when translating, using cycle notation. -/
  reorder? : Option ArgReorder := .none
  /-- The arguments that should be omitted when translating -/
  omit? : Option ArgOmit := .none
  /-- The argument used to determine whether this constant should be translated. -/
  relevantArg? : Option RelevantArg := .none
  /-- The attributes which we want to give to the original and translated declaration.
  For `simps` this will also add generated lemmas to the translation dictionary. -/
  attrs : Array Attribute := #[]
  /-- A list of positions of type variables that should not be translated. -/
  dontTranslate : List Nat := []
  /-- The `Syntax` element corresponding to the translation attribute,
  which we need for adding definition ranges, and for logging messages. -/
  ref : Syntax
  /-- An optional flag stating that the translated declaration already exists.
  If this flag is wrong about whether the translated declaration exists, we raise a linter error.
  Note: the linter will never raise an error for inductive types and structures. -/
  existing : Bool := false
  /-- An optional flag stating that the target of the translation is the target itself.
  This can be used to reorder arguments, such as in
  `attribute [to_dual self (reorder := 3 4)] LE.le`.
  If `self := true`, we should also have `existing := true`. -/
  self : Bool := false
  /-- An optional flag for not giving the new declaration a user-facing name.
  This is achieved by appending e.g. `_to_dual_1` to the name of the original declaration. -/
  none : Bool := false
  /-- A map specifying the binder names of the translated declaration. -/
  rename : NameMap Name := {}

/-- Run `applyReplacementFun` on the given `srcDecl` to make a new declaration with name `tgt`. -/
def updateDecl (t : TranslateData) (tgt : Name) (srcDecl : ConstantInfo)
    (reorder : ArgReorder) (omissions : ArgOmit) (dont : List Nat)
    (unfoldBoundaries? : Option UnfoldBoundary.UnfoldBoundaries) (rename : NameMap Name) :
    MetaM (ConstantInfo × RelevantArg) := do
  unless srcDecl.all == [srcDecl.name] do
    throwError "`{t.attrName}` does not support mutually recursive declarations."
  let decl := srcDecl.updateName tgt
  let decl := decl.updateAll [tgt]
  let mut type := decl.type
  let mut value := decl.value! (allowOpaque := true)
  if let some b := unfoldBoundaries? then
    type ← b.insertBoundaries type t.attrName
    value ← b.cast (← b.insertBoundaries value t.attrName) type t.attrName
  trace[translate_detail] "Value before translation:{indentExpr value}"
  let (value', relevantArg₁) ← applyReplacementLambda t dont value
  value ← reorderLambda reorder value'
  value ← omitLambda omissions value
  if let some b := unfoldBoundaries? then
    value ← b.unfoldInsertions value
  let decl := decl.updateValue value
  let (type', relevantArg₂) ← applyReplacementForall t dont <|
    GuessName.renameBinderNames (t.guessNameExt.getState (← getEnv)) rename type
  type ← reorderForall reorder type'
  type ← omitForall omissions type
  if let some b := unfoldBoundaries? then
    type ← b.unfoldInsertions type
  return (decl.updateType type, .min relevantArg₁ relevantArg₂)

/--
Translate the source declaration and then run `addDecl`. If the kernel throws an error,
try to emit a better error message.

For efficiency in `to_dual`, we first run `updateDecl` without any `UnfoldBoundaries`,
and only if that fails do we try to include them.
The reason is that in the most common case, `to_dual` succeeds without needing to insert
unfold boundaries, and figuring out whether to insert them can be quite expensive.
-/
def updateAndAddDecl (t : TranslateData) (tgt : Name) (srcDecl : ConstantInfo)
    (reorder : ArgReorder) (omissions : ArgOmit) (dont : List Nat) (rename : NameMap Name) :
    MetaM (ConstantInfo × RelevantArg) :=
  -- Set `Elab.async` to `false` so that we can catch kernel errors.
  withOptions (Elab.async.set · false) do
  /- `addDecl` infers visibility from whether the name `tgt` is private, and exposure
  from the current value of `isExporting` (and whether the declaration is a theorem).
  So, we use `withExporting (isExporting := exposeBody)` around `addDecl`.
  We also need this around `updateDecl` to make sure all identifiers are recognized. -/
  let exposeBody := (← getEnv).hasExposedBody srcDecl.name
  let decl ← withExporting (isExporting := exposeBody) do←
    if let some unfoldBoundaries := t.unfoldBoundaries? then
      let env ← getEnv
      -- First attempt to generate the translation without unfold boundaries.
      let declAttempt ← updateDecl t tgt srcDecl reorder omissions dont none rename
      try
        addDecl declAttempt.1.toDeclaration!
        trace[translate_detail] "generating\n{tgt} : {declAttempt.1.type} :=\
          {indentExpr <| declAttempt.1.value! (allowOpaque := true)}"
        return declAttempt -- early return
      catch _ =>
        setEnv env
        updateDecl t tgt srcDecl reorder omissions dont (unfoldBoundaries.getState env) rename
    else
      updateDecl t tgt srcDecl reorder omissions dont none rename
  let value := decl.1.value! (allowOpaque := true)
  trace[translate_detail] "generating\n{tgt} : {decl.1.type} :={indentExpr value}"
  try
    withExporting (isExporting := exposeBody) <| addDecl decl.1.toDeclaration!
    return decl
  catch ex =>
    try
      check decl.1.type
    catch ex =>
      throwError "`@[{t.attrName}]` failed to add declaration `{.ofConstName decl.1.name}`.\n  \
        The translated type is not type correct.\n\
        {ex.toMessageData}\n\n\
        For help, see the docstring of `to_additive`, section `Troubleshooting`."
    withExporting (isExporting := exposeBody) do
    try
      check value
    catch ex =>
      throwError "`@[{t.attrName}]` failed to add declaration `{.ofConstName decl.1.name}`.\n  \
        The translated value is not type correct.\n\
        {ex.toMessageData}\n\n\
        For help, see the docstring of `to_additive`, section `Troubleshooting`."
    unless ← isDefEq (← inferType value) decl.1.type do
      throwError "`@[{t.attrName}]` failed to add declaration `{.ofConstName decl.1.name}`.\n  \
        The translated value does not have the translated type.\n\
        The value{indentExpr value}\nhas type{indentExpr (← inferType value)}\n\
        but is expected to have type{indentExpr decl.1.type}\n\n\
        For help, see the docstring of `to_additive`, section `Troubleshooting`."
    throwError "`@[{t.attrName}]` failed to add declaration `{.ofConstName decl.1.name}`. \
      Nested error message:\n{ex.toMessageData}"

/-- Unfold `simp`, `gcongr` and `hcongr`/`congr_simp` auxlemmas in the type and value.
The reason why we can't just translate them is that they are generated by the `@[simp]` attribute,
so it would require a change in the implementation of `@[simp]` to add these translations.
Additionally, these lemmas have very short proofs, so unfolding them is not costly. -/
def declUnfoldSimpAuxLemmas (decl : ConstantInfo) : MetaM ConstantInfo := do
  let unfold (e : Expr) := deltaExpand e (allowOpaque := true) fun
    | .str _ s => "_simp_".isPrefixOf s || "_gcongr_".isPrefixOf s ||
        isHCongrReservedNameSuffix s || s == congrSimpSuffix
    | _ => false
  let mut decl := decl
  decl := decl.updateType <| ← unfold decl.type
  if let some v := decl.value? (allowOpaque := true) then
    decl := decl.updateValue <| ← unfold v
  return decl

/-- Find the target name of `src`, which is assumed to have been selected by `findAuxDecls`. -/
def findTargetName (env : Environment) (t : TranslateData) (src rootSrc rootTgt : Name) :
    CoreM Name := do
  /- This covers auxiliary declarations like `match_i` and `proof_i`. -/
  if let some post := (privateToUserName rootSrc).isPrefixOf? (privateToUserName src) then
    let tgt := rootTgt ++ post
    return if isPrivateName src then mkPrivateName env tgt else tgt
  if src.hasMacroScopes then
    mkFreshUserName src.eraseMacroScopes
  else
    withDeclNameForAuxNaming src do mkAuxDeclName (Name.mkSimple s!"_{t.attrName.toString}")

/-- Returns a `NameSet` of auxiliary constants in `decl` that might have been generated
when adding `pre` to the environment, and which hence might need to be translated.
Examples include `pre.match_5`, `pre._proof_2`, `someOtherDeclaration._proof_2` and `wrapped✝`.
The reason why we have to include `_proof_i` lemmas from other declarations is that there is a
cache of such proofs, and previous such auxiliary proofs are reused when possible.
These auxiliary declarations may be private or not, independent of whether `pre` is private.
`wrapped✝` is generated by `irreducible_def`, and it has macro scopes.
-/
def findAuxDecls (decl : ConstantInfo) (pre : Name) : CoreM (Array Name) := do
  let env ← withoutExporting getEnv
  return (Expr.app decl.type (decl.value! (allowOpaque := true))).foldConsts #[] fun n l ↦
    if (env.find? n).any (·.hasValue (allowOpaque := true)) &&
      ((match n with | .str _ s => "_proof_".isPrefixOf s | _ => false) ||
      (privateToUserName n).getPrefix == privateToUserName pre || n.hasMacroScopes) then
      l.push n
    else
      l

/--
Return the `relevant_arg` option based on the computed `relevantArg`
and optionally the given `relevant_arg` (`given?`).

For terms, `relevantArg` can always be inferred from the type, so we trust `relevantArg`.
For types, `.noArg` is replaced with `.arg 0`.
This heuristic is useful for types like `Mul`, `LinearOrder` and `WithTop`.
-/
def getRelevantArg (t : TranslateData) (relevantArg : RelevantArg) (given? : Option RelevantArg)
    (src : Name) (isMainTranslation : Bool := true) : CoreM RelevantArg := do
  let isType := (← getConstInfo src).type.getForallBody.isSort
  let relevantArg := if isType && relevantArg == .noArg then .arg 0 else relevantArg
  let some relevantArg' := given? | return relevantArg
  if isMainTranslation then
    if relevantArg == relevantArg' then
      Linter.logLintIf linter.translate.relevantArg (← getRef) m!"\
        `{t.attrName}` correctly autogenerated `(relevant_arg := {relevantArg'})` for \
        `{.ofConstName src}`.\nYou may remove the option."
    else if !isType then
      Linter.logLintIf linter.translate.relevantArg (← getRef) m!"\
        `{t.attrName}` determined that `(relevant_arg := {relevantArg})` \
        is the right option for `{.ofConstName src}`, \
        rather than `(relevant_arg := {relevantArg'})`.\nYou may remove the option."
  return relevantArg'

/--
If `src` is a class projection or class constructor, ensure that the class itself
has a translation. This ensures that `relevant_arg` will be inferred correctly.

For example, for `LE.le` and `GE.ge` we infer `(relevant_arg := α)` because `α` appears in `LE α`,
where it is a relevant argument.
-/
def ensureClassTranslated (t : TranslateData) (cfg : Config) (src : Name) : CoreM Unit := do
  if let .ctorInfo info ← getConstInfo src then
    if isClass (← getEnv) info.induct then
      translateClass info.induct
  else if let some { fromClass := true, ctorName, .. } ← getProjectionFnInfo? src then
    let .ctorInfo info ← getConstInfo ctorName | throwError "invalid projection {src}"
    translateClass info.induct
where
  /-- If `cls` has no translation, give it a translation to itself. -/
  translateClass (cls : Name) : CoreM Unit := do
    if (findTranslation? (← getEnv) t cls).isNone then
      let type := (← getConstInfo cls).type
      let (type', relevantArg) ← applyReplacementForall t cfg.dontTranslate type |>.run'
      unless ← (withReducible (isDefEq type' type)).run' do
        throwError "The type of `{.ofConstName cls}` does not translate to itself, \
          but to{indentExpr type'}"
      let relevantArg ← getRelevantArg t relevantArg cfg.relevantArg? cls
        (isMainTranslation := false)
      modifyEnv (t.translations.addEntry · (cls, { translation := cls, relevantArg }))

/-- Translate the declaration `src` and recursively all declarations `rootSrc._proof_i`
occurring in `src` using the `translations` dictionary.

* `rootSrc` is the declaration that got the translation attribute and `rootTgt` is its target.
* `src` is assumed to have a value available in the environment.
* `reorder`, `omitted` and `rename` are only used for the translation of `src`.
-/
partial def transformDeclRec (t : TranslateData) (cfg : Config) (rootSrc rootTgt src : Name)
    (reorder : ArgReorder := {}) (omitted : ArgOmit := {}) (rename : NameMap Name := {}) :
    CoreM Unit := do
  trace[translate_detail] "visiting `{.ofConstName src}`"
  -- if we have already translated this declaration, we do nothing.
  if (findTranslation? (← getEnv) t src).isSome && src != rootSrc then
    return
  -- if this declaration is not `rootSrc` and not an internal declaration, we return an error,
  -- since we should have already translated this declaration.
  if src != rootSrc && !src.isInternalDetail then
    throwError "The declaration {rootSrc} depends on the declaration {src} \
    which is in the namespace {rootSrc}, but does not have the `@[{t.attrName}]` attribute. \
    This is not supported.\nWorkaround: move {src} to a different namespace."
  -- Ensure `tgt` is private if and only if `src` is.
  withExporting (isExporting := !isPrivateName src) do
  -- we find, or guess, the translated name of `src`
  let tgt ← findTargetName (← getEnv) t src rootSrc rootTgt
  -- we skip if we already transformed this declaration before.
  if (← getEnv).contains tgt then
    if tgt == src then
      -- Note: this can happen for equation lemmas of declarations without a translation.
      trace[translate_detail] "Auxiliary declaration {src} will be translated to itself."
    else
      trace[translate_detail] "Already visited {tgt} as translation of {src}."
    return
  let srcDecl ← withoutExporting do getConstInfo src
  -- we first unfold all auxlemmas, since they are not always able to be translated on their own
  let srcDecl ← withoutExporting do MetaM.run' do declUnfoldSimpAuxLemmas srcDecl
  -- we then transform all auxiliary declarations generated when elaborating `rootSrc`
  for n in ← findAuxDecls srcDecl rootSrc do
    transformDeclRec t cfg rootSrc rootTgt n
  -- We still lack a heuristic that automatically infers the `dontTranslate`,
  -- so for now we do a best guess based on argument names.
  let dontTranslate ← if cfg.dontTranslate.isEmpty then pure [] else
    if src == rootSrc then pure cfg.dontTranslate else
      let namesPre := (← getConstInfo rootSrc).type.getForallBinderNames
      let namesSrc := (← getConstInfo src).type.getForallBinderNames
      pure <| cfg.dontTranslate.filterMap (namesPre[·]? >>= namesSrc.idxOf?)
  -- now transform the source declaration
  let (tgtDecl, relevantArg) ←
    MetaM.run' <| updateAndAddDecl t tgt srcDecl reorder omitted dontTranslate rename
  let relevantArg ←
    if src == rootSrc then
      getRelevantArg t relevantArg cfg.relevantArg? src
    else
      pure relevantArg
  insertTranslation t src tgt { reorder } ⟨omitted⟩ relevantArg
  if src == rootSrc && srcDecl.isThm && tgtDecl.type == srcDecl.type then
    Linter.logLintIf linter.translate.redundant (← getRef)
      m!"`{t.attrName}` did not change the type \
      of theorem `{.ofConstName src}`. Please remove the attribute."
  /- If `src` is explicitly marked as `noncomputable`, then add the new decl as a declaration but
  do not compile it, and mark is as noncomputable. Otherwise, only log errors in compiling if `src`
  has executable code.

  Note that `noncomputable section` does not explicitly mark noncomputable definitions as
  `noncomputable`, but simply abstains from logging compilation errors.

  This is not a perfect solution, as ideally we *should* complain when `src` should
  produce executable code but fails to do so (e.g. outside of `noncomputable section`). However,
  the `messages` and `infoState` are reset before this runs, so we cannot check for compilation
  errors on `src`. The scope set by `noncomputable` section lives in the `CommandElabM` state
  (which is inaccessible here), so we cannot test for `noncomputable section` directly.
  See [Zulip](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/to_additive.20and.20noncomputable/with/310541981). -/
  if isNoncomputable (← getEnv) src then
    modifyEnv (addNoncomputable · tgt)
  else
    if isMarkedMeta (← getEnv) src then
      -- We need to mark `tgt` as `meta` before running `compileDecl`
      modifyEnv (markMeta · tgt)
    compileDecl tgtDecl.toDeclaration! (logErrors := (IR.findEnvDecl (← getEnv) src).isSome)
  if let .defnInfo { hints := .abbrev, .. } := tgtDecl then
    if (← getReducibilityStatus src) == .reducible then
      setReducibilityStatus tgt .reducible
    if Compiler.getInlineAttribute? (← getEnv) src == some .inline then
      MetaM.run' <| Meta.setInlineAttribute tgt
  -- now add declaration ranges so jump-to-definition works
  -- note: we currently also do this for auxiliary declarations, while they are not normally
  -- generated for those. We could change that.
  addDeclarationRangesFromSyntax tgt (← getRef)
  if isProtected (← getEnv) src then
    modifyEnv (addProtected · tgt)
  if defeqAttr.hasTag (← getEnv) src then
    /- It can be that `src` holds reflexively but `tgt` doesn't, so we need to use `inferDefEqAttr`.
    For example in `Ici_inter_Iic : Ici a ∩ Iic b = Icc a b := rfl`. -/
    MetaM.run' <| inferDefEqAttr tgt
    /- Under the strict `@[defeq]` inference of lean4#13492, `inferDefEqAttr` tags the
    additive translation only `@[backward_defeq]` even when the multiplicative source is
    `@[defeq]` and the additive proof is rfl-shaped, because `withReducibleAndInstances`
    `isDefEq` checks fail systematically for `to_additive`-generated additive lemmas
    (the additive instance projections don't reduce at instance transparency).
    To keep the simp/dsimp behaviour symmetric between additive and multiplicative
    versions, promote `tgt` to `@[defeq]` whenever the source is `@[defeq]` and the
    translated proof is at least rfl-shaped (i.e. `@[backward_defeq]` was inferred). -/
    if backwardDefeqAttr.hasTag (← getEnv) tgt && !defeqAttr.hasTag (← getEnv) tgt then
      defeqAttr.setTag tgt
  if let some matcherInfo ← getMatcherInfo? src then
    Match.addMatcherInfo tgt matcherInfo
  -- necessary so that e.g. match equations can be generated for `tgt`
  enableRealizationsForConst tgt

/-- Copy the instance attribute in a `to_additive`

[todo] it seems not to work when the `to_additive` is added as an attribute later. -/
def copyInstanceAttribute (src tgt : Name) : CoreM Unit := do
  if let some prio ← getInstancePriority? src then
    let attr_kind := (← getInstanceAttrKind? src).getD .global
    -- Copy `instance_reducible` / `instance_reducible` status before adding instance attribute
    match (← getReducibilityStatus src) with
    | .implicitReducible => setReducibilityStatus tgt .implicitReducible
    | .instanceReducible => setReducibilityStatus tgt .instanceReducible
    | _ => pure ()
    trace[translate_detail] "Making {tgt} an instance with priority {prio}."
    addInstance tgt attr_kind prio |>.run'

open Batteries.Tactic.Alias in
/-- If `src` was declared with `alias`, then record `tgt` as an alias,
and give it an alias-style docstring if it doesn't have a doc-string already -/
def copyAliasAttribute (t : TranslateData) (src tgt : Name) : CoreM Unit := do
  if let some srcInfo ← getAliasInfo? src then
    let env ← getEnv
    let tgtInfo? := match srcInfo with
      | .plain n => .plain <$> findTranslationName? env t n
      | .forward n => .forward <$> findTranslationName? env t n
      | .reverse n => .reverse <$> findTranslationName? env t n
    if let some tgtInfo := tgtInfo? then
      setAliasInfo tgtInfo tgt
      addAliasDocstring tgt tgtInfo

/-- Warn the user when the declaration has an attribute. -/
def warnAttrCore (f : Environment → Name → Bool)
    (thisAttr attrName src tgt : Name) : CoreM Unit := do
  if f (← getEnv) src then
    Linter.logLintIf linter.existingAttributeWarning (← getRef) <|
      m!"The source declaration {src} was given attribute {attrName} before calling @[{thisAttr}]. \
         The preferred method is to use `@[{thisAttr} (attr := {attrName})]` to apply the \
         attribute to both {src} and the target declaration {tgt}." ++
      if thisAttr == `to_additive then
        m!"\nSpecial case: If this declaration was generated by @[to_additive] \
          itself, you can use @[to_additive (attr := to_additive, {attrName})] on the original \
          declaration."
      else ""

/-- Warn the user when the declaration has a simple scoped attribute. -/
def warnAttr {α β : Type} [Inhabited β] (attr : SimpleScopedEnvExtension α β)
    (f : β → Name → Bool) (thisAttr attrName src tgt : Name) : CoreM Unit :=
  warnAttrCore (f <| attr.getState ·) thisAttr attrName src tgt

/-- Warn the user when the declaration has a parametric attribute. -/
def warnParametricAttr {β : Type} [Inhabited β] (attr : ParametricAttribute β)
    (thisAttr attrName src tgt : Name) : CoreM Unit :=
  warnAttrCore (attr.getParam? · · |>.isSome) thisAttr attrName src tgt

/-- Return the provided target name or autogenerate one if one was not provided. -/
def targetName (t : TranslateData) (cfg : Config) (src : Name) : CoreM Name := do
  if cfg.self then
    if cfg.target != .anonymous then
      logWarning m!"`{t.attrName} self` ignores the provided name {cfg.target}"
    return src
  if cfg.none then
    if cfg.target != .anonymous then
      logWarning m!"`{t.attrName} none` ignores the provided name {cfg.target}"
    return ← withDeclNameForAuxNaming src do
      mkAuxDeclName <| .mkSimple ("_" ++ t.attrName.toString)
  let .str pre s := src | throwError "{t.attrName}: can't transport {src}"
  trace[translate_detail] "The name {s} splits as {open GuessName in s.splitCase}"
  -- Auto-generated name of the resulting declaration, without prior namespace components.
  let translatedName := GuessName.guessName (t.guessNameExt.getState (← getEnv)) s
  let translatedNamespace := translateNamespace (← getEnv) pre
  let autoGeneratedName := translatedNamespace.str translatedName
  -- Heuristic: if a new name is manually provided which has fewer components than `src`,
  -- prepend the first components from `src` to create a translated name of the same depth.
  let resultingName := if cfg.target == .anonymous then autoGeneratedName else
    -- A provided name starting with `_root_` disables the namespace length heuristic.
    if rootNamespace.isPrefixOf cfg.target then removeRoot cfg.target
    else (translatedNamespace.splitAt (cfg.target.getNumParts - 1)).1 ++ cfg.target
  if resultingName == src then
    throwError "{t.attrName}: the generated translated name equals the original name `{src}`.\n\
    If this is intentional, use the `@[{t.attrName} self]` syntax.\n\
    Otherwise, check that your declaration name is correct \
    (if your declaration is an instance, try naming it)\n\
    or provide a translated name using the `@[{t.attrName} my_add_name]` syntax."
  if cfg.target != .anonymous && autoGeneratedName == resultingName then
    Linter.logLintIf linter.translate.generateName (← getRef) m!"\
      `{t.attrName}` correctly autogenerated target name for {src}.\n\
      You may remove the explicit argument {cfg.target}."
  if cfg.target != .anonymous then
    trace[translate_detail] "The automatically generated name would be {autoGeneratedName}"
  return resultingName
where
  translateNamespace (env : Environment) (n : Name) : Name :=
    let n' := Name.mapPrefix (findTranslationName? env t) n
    if n' == n && isPrivateName n then
      mkPrivateName env <| .mapPrefix (findTranslationName? env t) (privateToUserName n)
    else
      n'

/-- Verify that the type of `srcDecl` translates to that of `tgtDecl`.
Also try to autogenerate the `reorder` and `relevant_arg` options for this translation. -/
partial def checkExistingType (t : TranslateData) (src tgt : Name) (cfg : Config)
    (isMainTranslation := true) :
    MetaM (Reorder × RelevantArg) := withoutExporting do
  withTraceNode `translate_detail (fun _ =>
    return m!"checking translation `{.ofConstName src}` → `{.ofConstName tgt}`") do
  let srcDecl ← getConstInfo src
  let tgtDecl ← getConstInfo tgt
  unless srcDecl.numLevelParams == tgtDecl.numLevelParams do
    throwError "`{t.attrName}` validation failed:\n  expected {srcDecl.numLevelParams} \
      universe levels, but `{.ofConstName tgt}` has {tgtDecl.numLevelParams} universe levels"
  let mut srcType := srcDecl.type
  let unfoldBoundaries? ← t.unfoldBoundaries?.mapM (return ·.getState (← getEnv))
  if let some b := unfoldBoundaries? then
    srcType ← b.insertBoundaries srcType t.attrName
  let (srcType', relevantArg) ← applyReplacementForall t cfg.dontTranslate srcType
  srcType := srcType'
  let reorderGuess ← withTraceNode `translate_detail (fun _ =>
    return m!"guessing the reorder between `{srcType}` and `{tgtDecl.type}`") do
    guessReorder srcType tgtDecl.type
  trace[translate_detail] "The guessed reorder is {reorderGuess}"
  let reorder ←
    let some reorder := cfg.reorder? | pure reorderGuess
    if reorder.range > srcType.getForallArity then
      if isMainTranslation then
        throwError "The given (reorder := {reorder}) is out of bounds for `{.ofConstName src}`"
      else
        pure reorderGuess
    else if isMainTranslation then
      if reorder == reorderGuess then
        Linter.logLintIf linter.translate.reorder (← getRef) m!"\
          `{t.attrName}` correctly autogenerated `(reorder := {reorderGuess})` for {src}.\n\
          You may remove the `(reorder := {reorder})` argument."
      pure reorder
    else
      -- Heuristic: take the biggest one from `reorder` and `reorderGuess`,
      -- because that is probably the one that isn't missing any reorderings.
      if reorderGuess.perm.length < reorder.perm.length then
        pure reorder
      else
        pure reorderGuess
  let omissions := cfg.omit?.getD {}
  if omissions.range > srcType.getForallArity then
    if isMainTranslation then
      throwError "The given (omit := {omissions}) is out of bounds for `{.ofConstName src}`"
  if isMainTranslation && cfg.self &&
      reorder.isEmpty && omissions.isEmpty && cfg.relevantArg?.isNone then
    Linter.logLintIf linter.translate.redundant (← getRef) m!"\
      `{t.attrName} self` is redundant when none of the arguments are reordered or omitted \
      and no `(relevant_arg := ...)` is provided.\nPlease remove the attribute, or provide \
      an explicit `(reorder := ...)`, `(omit := ...)` or `(relevant_arg := ...)` argument.\n\
      If you need to give a hint to `{t.attrName}` to translate expressions involving `{src}`,\n\
      use `{t.attrName}_do_translate` instead"
  srcType ← reorderForall reorder srcType
  srcType ← omitForall omissions srcType
  if let some b := unfoldBoundaries? then
    srcType ← b.unfoldInsertions srcType
  -- We rely on unification to determine how the universe parameters need to be reordered.
  let levels ← mkFreshLevelMVars srcDecl.numLevelParams
  srcType := srcType.instantiateLevelParams srcDecl.levelParams levels
  let tgtType := tgtDecl.type
  unless ← withReducible <| isDefEq srcType tgtType do
    throwError "`{t.attrName}` validation failed: expected{indentExpr srcType}\n\
      but `{.ofConstName tgt}` has type{indentExpr tgtType}"
  -- Process any remaining universe constraints, to assign all universe metavariables.
  discard <| processPostponed (mayPostpone := false) (exceptionOnFailure := true)
  let tgtParams := tgtDecl.levelParams.toArray
  let params ← levels.mapIdxM fun i level ↦ do
    match ← instantiateLevelMVars level with
    | .param u => return u
    | _ =>
      -- For example in `HasLimitsOfSize`, not all universe levels appear in the type.
      -- In that case, default to not permuting the universe levels.
      return tgtParams[i]!
  let some univReorder := getPermutation params.toArray tgtParams |
    throwError "inferred universe parameters {params} \
      are not a reordering of {srcDecl.levelParams}."
  let relevantArg ← getRelevantArg t relevantArg cfg.relevantArg? src isMainTranslation
  return ({ univReorder, reorder }, relevantArg)

/-- A version of `insertTranslation` that checks whether the translation is valid,
and throws an error if it is invalid. -/
def insertTranslationChecked (t : TranslateData) (src tgt : Name) (cfg : Config)
    (isMainTranslation : Bool) (allowDuplicate unfold := false) : CoreM Unit := do
  let (reorder, relevantArg) ←
    checkExistingType t src tgt cfg (isMainTranslation := isMainTranslation) |>.run'
  insertTranslation t src tgt reorder ⟨cfg.omit?.getD {}⟩ relevantArg
    (allowDuplicate := allowDuplicate) (unfold := unfold)

/-- Add translations from `srcs` to `tgts`, trying all pairings until one
succeeds. -/
def insertTranslationsChecked (t : TranslateData) (srcs tgts : Array Name) (cfg : Config)
    (allowDuplicate := false) :
    CoreM Unit := do
  if srcs.size != tgts.size then throwError "{srcs} and {tgts} should be of equal lenght"
  let mut tgts := tgts
  for src in srcs do
    let result : Except MessageData Nat ← id do
      let mut errors := .nil
      for h : i in 0...tgts.size do
        try
          insertTranslationChecked t src tgts[i] cfg
            (isMainTranslation := false) (allowDuplicate := allowDuplicate)
          return .ok i
        catch ex =>
          errors :=  m!"{errors}\n\n{ex.toMessageData}"
      return .error errors
    match result with
    | .ok i => tgts := tgts.eraseIdx! i
    | .error errors =>
      Linter.logLintIf linter.translate.warnInvalid (← getRef) m!"\
        @[{t.attrName}] failed to add a translation from `{.ofConstName src}` \
        to any of `{tgts.map MessageData.ofConstName}`.\n\
        If this translation is not needed, feel free to silence this warning.\n\
        Otherwise, please silence this warning and add a translation manually.\n\
        Errors:{errors}"

/-- `translateLemmas` runs `runAttr` on all elements of `names` and adds translations between
the generated lemmas (the output of `t`).  `names` must be non-empty. -/
def translateLemmas (t : TranslateData) (names : Array Name)
    (desc : String) (cfg : Config) (runAttr : Name → CoreM (Array Name)) : CoreM Unit := do
  let auxLemmas ← names.mapM runAttr
  let nLemmas := auxLemmas[0]!.size
  for nm in names, lemmas in auxLemmas do
    unless lemmas.size == nLemmas do
      throwError "{names[0]!} and {nm} do not generate the same number of {desc}."
  for srcLemmas in auxLemmas, tgtLemmas in auxLemmas.eraseIdx! 0 do
    let env ← getEnv
      -- Only add a translation if one doesn't already exist.
      -- This occurs for the `_assoc` lemmas from `to_dual (attr := reassoc)`.
    let srcLemmas := srcLemmas.filter fun lem ↦ (findTranslation? env t lem).isNone
    let tgtLemmas := tgtLemmas.filter fun lem ↦ (findTranslation? env t lem).isNone
    insertTranslationsChecked t srcLemmas tgtLemmas cfg

/-- if `f src = #[a_1, ..., a_n]` and `f tgt = #[b_1, ... b_n]` then `proceedFieldsAux src tgt f`
will insert translations from `a_i` to `b_i`. -/
def proceedFieldsAux (t : TranslateData) (src tgt : Name) (cfg : Config)
    (f : Name → Array Name) : CoreM Unit := do
  let srcFields := f src
  let tgtFields := f tgt
  if srcFields.size != tgtFields.size then
    throwError "Failed to map fields of {src}, {tgt} with {srcFields} ↦ {tgtFields}.\n \
      Lengths do not match."
  insertTranslationsChecked t srcFields tgtFields cfg (allowDuplicate := true)

/-- Add the structure fields of `src` to the translations dictionary
so that they will be translated correctly. -/
def proceedFields (t : TranslateData) (src tgt : Name) (cfg : Config) : CoreM Unit := do
  let env ← getEnv
  let aux := proceedFieldsAux t src tgt cfg
  -- add translations for the structure fields
  aux fun declName ↦
    if isStructure env declName then
      let info := getStructureInfo env declName
      Array.ofFn (n := info.fieldNames.size) (info.getProjFn? · |>.get!)
    else
      #[]
  -- add translations for the automatically generated instances with `extend`.
  aux fun declName ↦
    if isStructure env declName then
      getStructureInfo env declName |>.parentInfo
        |>.filterMap fun c ↦ if !c.subobject then c.projFn else none
    else
      #[]
  -- add translations for the constructors of an inductive type
  aux fun declName ↦ match env.find? declName with
    | some (ConstantInfo.inductInfo { ctors, .. }) => ctors.toArray
    | _ => #[]

/-- Elaboration of the `(rename := ...)` option. -/
def elabRename (stx : Array (TSyntax ``renameRule)) (declName : Name) (argNames : Array Name) :
    MetaM (NameMap Name) :=
  stx.foldlM elabRule {}
where
  elabRule rename stx := do
    match stx with
    | `(renameRule| $old → $new) =>
      addRule old new rename
    | `(renameRule| $first ↔ $second) =>
      addRule first second rename >>= addRule second first
    | _ => throwUnsupportedSyntax
  addRule old new rename := do
    if !argNames.contains old.getId then
      throwErrorAt old
        "invalid argument `{old.getId}`, it is not an argument of `{.ofConstName declName}`"
    if rename.contains old.getId then
      throwErrorAt old "rename rule for `{old.getId}` already specified"
    return rename.insert old.getId new.getId

/--
In a `deprecated` attribute without a target, if `declName` is an alias,
set the deprecation target to the declaration it is an alias of.
-/
def setDeprecatedTarget (declName : Name) (attr : Attribute) : CoreM Attribute := do
  if let `(attr| deprecated%$tk
      $[$desc:str]? $[$typeChanged?]? $[(since := $since)]?) := attr.stx then
    if let some info ← Batteries.Tactic.Alias.getAliasInfo? declName then
      let stx ← `(attr| deprecated%$tk $(mkCIdent info.name)
        $[$desc:str]? $[$typeChanged?]? $[(since := $since)]?)
      return { attr with stx }
  return attr

/-- In a `deprecated` or `inherit_doc` attribute, translate the target declaration. -/
def translateAttribute (t : TranslateData) (attr : Attribute) : CoreM Attribute := do
  let translate (name : Syntax) : CoreM (Option Ident) := do
    let name ← realizeGlobalConstNoOverload name
    let some name := findTranslationName? (← getEnv) t name | return none
    return mkCIdent name
  match attr.stx with
  | `(attr| deprecated%$tk $name $[$desc]? $[$typeChanged?]? $[(since := $since)]?) =>
    let some name ← translate name | return attr
    return { attr with stx := ← `(attr|
      deprecated%$tk $name $[$desc]? $[$typeChanged?]? $[(since := $since)]?) }
  | `(attr| inherit_doc $name) =>
    let some name ← translate name | return attr
    return { attr with stx := ← `(attr| inherit_doc $name)}
  | _ => return attr

/-- Elaboration of the configuration options for a translation attribute. It is assumed that
* `stx[0]` is the attribute (e.g. `to_additive`)
* `stx[1]` is the optional tracing `?`
* `stx[2]` is the remaining `attrArgs`

TODO: Currently, we don't deduce any `dont_translate` arguments based on the type of `declName`.
In the future we would like that the presence of `MonoidAlgebra k G` will automatically
flag `k` as a type to not be translated. -/
def elabTranslationAttr (declName : Name) (stx : Syntax) : CoreM Config := do
  match stx[2] with
  | `(attrArgs| $hint $[$opts:bracketedOption]* $[$tgt]? $[$doc]?) =>
    MetaM.run' <| forallTelescope (← getConstInfo declName).type fun xs _ => do
    let argNames ← xs.mapM (·.fvarId!.getUserName)
    let mut attrs := #[]
    let mut reorder? := none
    let mut omit? := none
    let mut relevantArg? := none
    let mut dontTranslate := []
    let mut rename : NameMap Name := {}
    for opt in opts do
      match opt with
      | `(bracketedOption| (attr := $[$stxs],*)) =>
        attrs := attrs ++ stxs
      | `(bracketedOption| (reorder := $reorder)) =>
        if reorder?.isSome then
          throwErrorAt opt "cannot specify `reorder` multiple times"
        reorder? ← some <$> elabReorder reorder argNames xs (.ofConstName declName)
      | `(bracketedOption| (omit := $omitted)) =>
        if omit?.isSome then
          throwErrorAt opt "cannot specify `omit` multiple times"
        omit? ← some <$> elabOmit omitted argNames xs (.ofConstName declName)
      | `(bracketedOption| (relevant_arg := $n)) =>
        if relevantArg?.isSome then
          throwErrorAt opt "cannot specify `relevant_arg` multiple times"
        if let `($_:hole) := n then
          relevantArg? := some .noArg
        else
          relevantArg? := some <| .arg (← elabArgStx ⟨n.raw⟩ argNames xs (.ofConstName declName))
      | `(bracketedOption| (dont_translate := $[$types]*)) =>
        dontTranslate := dontTranslate ++
          (← types.toList.mapM (elabArgStx · argNames xs (.ofConstName declName)))
      | `(bracketedOption| (rename := $[$rules],*)) =>
        if !rename.isEmpty then
          throwErrorAt opt "cannot specify `rename` multiple times"
        rename ← elabRename rules declName argNames
      | _ => throwUnsupportedSyntax
    let mut existing := false; let mut self := false; let mut none := false
    match hint with
    | `(translationHint| existing) => existing := true
    | `(translationHint| self) => existing := true; self := true
    | `(translationHint| none) => none := true
    | _ => pure ()
    if let some omissions := omit? then
      if let some reorder := reorder? then
        let overlap := omissions.args.filter reorder.perm.toList.contains
        if !overlap.isEmpty then
          -- `overlap` has argument indices, we convert back to 1-based indexing.
          throwError "argument(s) {overlap.map (· + 1)} are supposed to be both omitted and \
            reordered: this is currently not supported."
    if (self || none) && !attrs.isEmpty then
      throwError "invalid `(attr := ...)` after `self` or `none`, \
        as there is no other declaration for the attributes.\n\
        Instead, you can write the attributes in the usual way."
    trace[translate_detail]
      "attributes: {attrs}; reorder arguments: {reorder?.elim "none" (·.toString)}; \
      omit arguments: {omit?.elim "none" (·.toString)}"
    return {
      trace := !stx[1].isNone
      target := match tgt with | some tgt => tgt.getId | _ => Name.anonymous
      attrs := ← (← liftCommandElabM (elabAttrs attrs)).mapM (setDeprecatedTarget declName ·)
      doc, reorder?, omit?, relevantArg?, dontTranslate, existing, self, none, rename,
      ref := match tgt with | some tgt => tgt.raw | _ => stx[0] }
  | _ => throwUnsupportedSyntax

mutual

/-- Apply attributes to the original and translated declarations. -/
partial def applyAttributes (t : TranslateData) (cfg : Config) (src tgt : Name) :
    TermElabM (Array Name) := do
  -- Warn users if the original declaration has an attribute
  if !cfg.existing && !cfg.none && linter.existingAttributeWarning.get (← getOptions) then
    let appliedAttrs ← getAllSimpAttrs src
    if appliedAttrs.size > 0 then
      let appliedAttrs := ", ".intercalate (appliedAttrs.toList.map toString)
      -- Note: we're not bothering to print the correct attribute arguments.
      Linter.logLintIf linter.existingAttributeWarning (← getRef) m!"\
        The source declaration {src} was given the simp-attribute(s) {appliedAttrs} before \
        calling @[{t.attrName}].\nThe preferred method is to use something like \
        `@[{t.attrName} (attr := {appliedAttrs})]`\nto apply the attribute to both \
        {src} and the target declaration {tgt}."
    warnAttr Lean.Meta.Ext.extExtension
      (fun b n => (b.tree.values.any fun t => t.declName = n)) t.attrName `ext src tgt
    warnAttr Lean.Meta.Rfl.reflExt (·.values.contains ·) t.attrName `refl src tgt
    warnAttr Lean.Meta.Symm.symmExt (·.values.contains ·) t.attrName `symm src tgt
    warnAttr Batteries.Tactic.transExt (·.values.contains ·) t.attrName `trans src tgt
    warnAttr Lean.Meta.coeExt (·.contains ·) t.attrName `coe src tgt
    warnParametricAttr Lean.Linter.deprecatedAttr t.attrName `deprecated src tgt
    warnAttrCore Term.elabAsElim.hasTag t.attrName `elab_as_elim src tgt
  -- add attributes
  -- the following is similar to `Term.ApplyAttributesCore`, but we hijack the implementation of
  -- `simps` and `to_additive`.
  let (additiveAttrs, attrs) := cfg.attrs.partition (·.name == t.attrName)
  let nestedDecls ←
    match h : additiveAttrs.size with
    | 0 => pure #[]
    | 1 =>
      let cfg ← elabTranslationAttr src additiveAttrs[0].stx
      addTranslationAttr t tgt cfg additiveAttrs[0].kind
    | _ => throwError "cannot apply {t.attrName} multiple times."
  let allDecls := #[src, tgt] ++ nestedDecls
  if attrs.size > 0 then
    trace[translate_detail] "Applying attributes {attrs.map (·.stx)} to {allDecls}"
  -- Sort the attributes based on their application time.
  let mut attrs₁ := #[]
  let mut attrs₂ := #[]
  let mut attrs₃ := #[]
  for attr in attrs do
    match getAttributeImpl (← getEnv) attr.name with
    | .error errMsg => throwError errMsg
    | .ok attrImpl =>
      match attrImpl.applicationTime with
      | .beforeElaboration => attrs₁ := attrs₁.push attr
      | .afterTypeChecking => attrs₂ := attrs₂.push attr
      | .afterCompilation => attrs₃ := attrs₃.push attr
  for attr in attrs₁ ++ attrs₂ ++ attrs₃ do
    if let some impl := (← generatingAttrs.get).find? attr.name then
      withRef attr.stx do withLogging do
        translateLemmas t allDecls "simps lemmas" cfg
          (impl · attr.stx attr.kind)
    else
      let mut attr := attr
      for decl in allDecls, i in 0...* do
        if i != 0 then
          attr ← translateAttribute t attr
        Term.applyAttributes decl #[attr]
  return nestedDecls

/-- Copies equation lemmas and attributes from `src` to `tgt`. -/
partial def copyMetaData (t : TranslateData) (cfg : Config) (src tgt : Name) :
    CoreM (Array Name) := do
  -- The equation lemmas can only be related if the value of `tgt` is the translated value of `src`.
  unless cfg.existing do
    if let some eqns := eqnsAttribute.find? (← getEnv) src then
      unless (eqnsAttribute.find? (← getEnv) tgt).isSome do
        for eqn in eqns do
          _ ← addTranslationAttr t eqn cfg
        eqnsAttribute.add tgt (eqns.map (findTranslationName? (← getEnv) t · |>.get!))
    else
      /- We need to generate all equation lemmas for `src` and `tgt`, even for non-recursive
      definitions. If we don't do that, the equation lemma for `src` might be generated later
      when doing a `rw`, but it won't be generated for `tgt`. -/
      translateLemmas t #[src, tgt] "equation lemmas" cfg fun nm ↦
        (·.getD #[]) <$> MetaM.run' (getEqnsFor? nm)
  applyAttributes t cfg src tgt |>.run'.run'

/-- `addTranslationAttr src cfg` adds a translation attribute to `src` with configuration `cfg`.
See the attribute implementation for more details.
It returns an array with names of translated declarations (usually 1, but more if there are nested
`to_additive` calls). -/
partial def addTranslationAttr (t : TranslateData) (src : Name) (cfg : Config)
    (kind := AttributeKind.global) : AttrM (Array Name) := do
  if (kind != AttributeKind.global) then
    throwError "`{t.attrName}` can only be used as a global attribute"
  withRef cfg.ref do
  withOptions (fun o => if cfg.trace then o.set `trace.translate true else o) do
  let tgt ← targetName t cfg src
  let alreadyExists ← realizeGlobalConst tgt
  if cfg.existing != alreadyExists && !(← isInductive src) && !cfg.self then
    Linter.logLintIf linter.translate.existing (← getRef) <|
      if alreadyExists then
        m!"The translated declaration `{.ofConstName tgt}` already exists. \
          Please specify this explicitly using `@[{t.attrName} existing]`."
      else
        m!"The translated declaration `{tgt}` doesn't exist. Please remove the option `existing`."
  if alreadyExists then
    ensureClassTranslated t cfg src
    insertTranslationChecked t src tgt cfg (isMainTranslation := true)
    -- since `tgt` already exists, we just need to
    -- add translations `src.x ↦ tgt.x'` for any subfields.
    trace[translate_detail] "declaration `{.ofConstName tgt}` already exists."
    proceedFields t src tgt cfg
  else
    unless (← withoutExporting do getConstInfo src).hasValue (allowOpaque := true) do
      throwError "`{t.attrName}` cannot translate `{.ofConstName src}` because it has no value."
    let reorder := cfg.reorder?.getD {}
    -- tgt doesn't exist, so let's make it
    transformDeclRec t cfg src tgt src reorder (cfg.omit?.getD {}) cfg.rename
  if let some doc := cfg.doc then
    if alreadyExists then
      logWarningAt doc <|
        if (← findInternalDocString? (← getEnv) tgt).isSome then
          m!"The target declaration `{.ofConstName tgt}` already has a docstring."
        else
          m!"This docstring should be added directly to `{.ofConstName tgt}`."
    -- TODO: `Syntax.missing` means we do not add binders to the context,
    -- so the docstring is going to have incomplete syntax highlighting.
    addDocString tgt Syntax.missing doc |>.run'.run'
  if !alreadyExists && !cfg.none then
    -- Copy the attribute from an `instance` declaration.
    copyInstanceAttribute src tgt
    -- Copy the attribute from an `alias` declaration.
    copyAliasAttribute t src tgt
  let nestedNames ← copyMetaData t cfg src tgt
  -- add pop-up information when mousing over the given translated name
  -- (the information will be over the attribute if no translated name is given)
  Term.addTermInfo' (← getRef) (← mkConstWithLevelParams tgt) (isBinder := !alreadyExists)
    |>.run' |>.run'
  return nestedNames.push tgt

end

/-- Given a constant `src`, add a translation for it, given by expression `tgt`. -/
def addTranslationFor (t : TranslateData) (src : Name) (tgt : Term)
    (dontTranslate : List Nat) (relevantArg? : Option RelevantArg) :
    TermElabM Unit := do
  withExporting (isExporting := !isPrivateName src) do withDeclNameForAuxNaming src do
  let cinfo ← getConstInfo src
  let isTheorem ← isProp cinfo.type
  let (type, inferredRelevantArg?) ← applyReplacementForall t dontTranslate cinfo.type
  let relevantArg ← getRelevantArg t inferredRelevantArg? relevantArg? src
  let name ← mkAuxDeclName (t.attrName.appendBefore "_")
  -- The new body should be exposed whenever `src` is not a theorem, to allow unfolding it.
  withExporting (isExporting := !isPrivateName src && !isTheorem) do
    let value ← forallBoundedTelescope type (numNiceForall type) fun xs type ↦ do
      mkLambdaFVars xs <| ← instantiateMVars <| ←
        Term.elabTermEnsuringType tgt type <* Term.synthesizeSyntheticMVarsNoPostponing
    addDecl <| ←
      if isTheorem then
        mkThmOrUnsafeDef { name, type, value, levelParams := cinfo.levelParams }
      else
        .defnDecl <$> mkDefinitionValInferringUnsafe name cinfo.levelParams type value .opaque
  insertTranslation t src name {} {} relevantArg (unfold := !isTheorem)
where
  /-- Return how many variables can be introduced without introducing one with an
  inaccessible username. -/
  numNiceForall : Expr → Nat
    | .forallE n _ b bi =>
      if bi.isExplicit && n.hasMacroScopes then 0 else numNiceForall b + 1
    | _ => 0

end Mathlib.Tactic.Translate
