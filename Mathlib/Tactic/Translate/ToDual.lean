/-
Copyright (c) 2025 Jovan Gerbscheid. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jovan Gerbscheid, Bryan Gin-ge Chen
-/
module

public import Mathlib.Tactic.Translate.TagUnfoldBoundary

/-!
# The `@[to_dual]` attribute.

The `@[to_dual]` attribute is used to translate declarations to their dual equivalent.
See the docstrings of `to_dual` and `to_additive` for more information.

Known limitations:

* When combining `to_additive` and `to_dual`, we need to make sure that all translations are added.
  For example `attribute [to_dual (attr := to_additive) le_mul] mul_le` should generate
  `le_mul`, `le_add` and `add_le`, and in particular should realize that `le_add` and `add_le`
  are dual to each other. Currently, this requires writing
  `attribute [to_dual existing le_add] add_le`.
* It is currently not possible for a constant to have multiple possible duals.
  This would be useful for constants that have orders on different types, such as `Monotone f`.
  If the domain and codomain of `f` are both dualized, then `Monotone f` is simply dual to itself.
  But there are also cases where only the domain or only the codomain should be dualized.
  Then, `Monotone f` would be dual to `Antitone f`.
  We may also want this feature for dualizing results about bicategories.
-/

public meta section

namespace Mathlib.Tactic.ToDual
open Lean Meta Elab Command Std Translate UnfoldBoundary

/-- This attribute has been deprecated. -/
syntax (name := to_dual_ignore_args) "to_dual_ignore_args" (ppSpace num)* : attr

deprecated_syntax to_dual_ignore_args "This attribute is now redundant. \
  to specify which argument is relevant, you can use `to_dual self (relevant_arg := ...)`"
  (since := "2026-09-27")

@[inherit_doc TranslateData.dontTranslateAttr]
syntax (name := to_dual_do_translate) "to_dual_do_translate" : attr

@[inherit_doc TranslateData.dontTranslateAttr]
syntax (name := to_dual_dont_translate) "to_dual_dont_translate" : attr

/--
The attribute `to_dual` can be used to automatically transport theorems
and definitions (but not inductive types and structures) to their dual version.
It uses the same implementation as `to_additive`.

To use this attribute, just write:

```
@[to_dual]
theorem max_comm' {α} [LinearOrder α] (x y : α) : max x y = max y x := max_comm x y
```

This code will generate a theorem named `min_comm'`. It is also
possible to manually specify the name of the new declaration:

```
@[to_dual le_max_left]
lemma min_le_left (a b : α) : min a b ≤ a := sorry
```

An existing documentation string will _not_ be automatically used, so if the theorem or definition
has a doc string, a doc string for the dual version should be passed explicitly to `to_dual`.

```
/-- The maximum is commutative. -/
@[to_dual /-- The minimum is commutative. -/]
theorem max_comm' {α} [LinearOrder α] (x y : α) : max x y = max y x := max_comm x y
```

Use the `(reorder := ...)` syntax to reorder the arguments compared to the dual declaration.
This is specified using cycle notation. For example `(reorder := α β, 5 6)` swaps the arguments
`α` and `β` with each other and the fifth and the sixth argument and `(reorder := 3 4 5)` will move
the fifth argument before the third argument. For example, this is used when tagging `LE.le`
with `to_dual self (reorder := 3 4)`, so that `a ≤ b` gets transformed into `b ≤ a`.

Use the `to_dual self` syntax to mark the lemma as its own dual. This is needed if the lemma is
its own dual, up to a reordering of its arguments. `to_dual self` (and `to_dual existing`) tries to
autogenerate the `(reorder := ...)` argument, so it is usually not necessary to give it explicitly.

Use the `to_dual existing` syntax to use an existing dual declaration,
instead of automatically generating it.

Use the `(attr := ...)` syntax to apply attributes to both the original and the dual version:

```
@[to_dual (attr := simp)] lemma min_self (a : α) : min a a = a := sorry
```

The `reassoc` attribute in category theory interacts with `to_dual` in a unique way, because it
generates `_assoc` theorems that aren't dual to any other theorem. To deal with this, the `reassoc`
attribute will add a `to_dual none` tag to an `_assoc` theorem if the original theorem was
already tagged with `to_dual`. This also works with `to_dual (attr := reassoc)`.

The `(rename := ...)` syntax can be used for specifying the argument names of the generated
declaration, overriding the automatic translation of names. For example, `(rename := x → a, y ↔ z)`
will translate `lemma min_foo (x y z : α) ...` to `lemma max_foo (a z y : α) ...`.

Some definitions are dual to something other than the dual of their value. Some examples:

* `Ico a b := { x | a ≤ x ∧ x < b }` is dual to `Ioc b a := { x | b < x ∧ x ≤ a }`.
* `Monotone f := ∀ ⦃a b⦄, a ≤ b → f a ≤ f b` is dual to itself.
* `DecidableLE α := ∀ a b : α, Decidable (a ≤ b)` is dual to itself.

To be able to translate a term involving such constants, `to_dual` needs to insert casts,
so that the term's correctness doesn't rely on unfolding them.
You can instruct `to_dual` to do this using the `to_dual_insert_cast` or `to_dual_insert_cast_fun`
commands.

When troubleshooting `to_dual`, you can see what it is doing by replacing it with `to_dual?` and/or
by using `set_option trace.translate_detail true`.
-/
syntax (name := to_dual) "to_dual" "?"? attrArgs : attr

@[inherit_doc to_dual]
macro "to_dual?" rest:attrArgs : attr => `(attr| to_dual ? $rest)

@[inherit_doc TranslateData.unfoldBoundaries?]
initialize unfoldBoundaries : UnfoldBoundaryExt ← registerUnfoldBoundaryExt

@[inherit_doc TranslateData.dontTranslateAttr]
initialize dontTranslateAttr : NameMapExtension Unit ← registerNameMapExtension _

/-- Maps names to their dual counterparts. -/
initialize translations : NameMapExtension TranslationInfo ← registerNameMapExtension _

initialize
  registerBuiltinAttribute {
    name := `to_dual_do_translate
    descr := "Auxiliary attribute for `to_dual` stating \
      that the operations on this type should be translated."
    add name _ _ := translations.add name { translation := name, relevantArg := .noArg} }
  registerBuiltinAttribute {
    name := `to_dual_dont_translate
    descr := "Auxiliary attribute for `to_dual` stating \
      that the operations on this type should not be translated."
    add name _ _ := dontTranslateAttr.add name () }

@[inherit_doc GuessName.GuessNameData.nameDict]
def nameDict : Std.HashMap String (List String) := .ofList [
  ("top", ["Bot"]),
  ("bot", ["Top"]),
  ("untop", ["Unbot"]),
  ("unbot", ["Untop"]),
  ("inf", ["Sup"]),
  ("sup", ["Inf"]),
  ("inf₂", ["Sup₂"]),
  ("sup₂", ["Inf₂"]),
  ("sinf", ["SSup"]),
  ("ssup", ["SInf"]),
  ("liminf", ["Limsup"]),
  ("limsup", ["Liminf"]),
  ("bliminf", ["Blimsup"]),
  ("blimsup", ["Bliminf"]),
  ("min", ["Max"]),
  ("max", ["Min"]),
  ("min?", ["Max?"]),
  ("max?", ["Min?"]),
  ("argmin", ["Argmax"]),
  ("argmax", ["Argmin"]),
  ("minimum", ["Maximum"]),
  ("maximum", ["Minimum"]),
  ("minimal", ["Maximal"]),
  ("maximal", ["Minimal"]),
  ("lower", ["Upper"]),
  ("upper", ["Lower"]),
  ("below", ["Above"]),
  ("above", ["Below"]),
  ("least", ["Greatest"]),
  ("greatest", ["Least"]),
  ("glb", ["LUB"]),
  ("lub", ["GLB"]),
  ("cofinal", ["Coinitial"]),
  ("coinitial", ["Cofinal"]),
  ("succ", ["Pred"]),
  ("pred", ["Succ"]),
  ("disjoint", ["Codisjoint"]),
  ("codisjoint", ["Disjoint"]),
  ("atom", ["Coatom"]),
  ("coatom", ["Atom"]),
  ("height", ["Coheight"]),
  ("coheight", ["Height"]),
  ("atoms", ["Coatoms"]),
  ("coatoms", ["Atoms"]),
  ("atomic", ["Coatomic"]),
  ("coatomic", ["Atomic"]),
  ("atomistic", ["Coatomistic"]),
  ("coatomistic", ["Atomistic"]),
  ("lfp", ["Gfp"]),
  ("gfp", ["Lfp"]),
  ("ioi", ["Iio"]),
  ("iio", ["Ioi"]),
  ("ici", ["Iic"]),
  ("iic", ["Ici"]),
  ("ioc", ["Ico"]),
  ("ico", ["Ioc"]),
  ("next", ["Prev"]),
  ("prev", ["Next"]),
  ("heyting", ["Coheyting"]),
  ("coheyting", ["Heyting"]),
  ("frame", ["Coframe"]),
  ("coframe", ["Frame"]),
  ("epigraph", ["Hypograph"]),
  ("hypograph", ["Epigraph"]),
  ("submartingale", ["Supermartingale"]),
  ("supermartingale", ["Submartingale"]),

  ("epi", ["Mono"]),
  /- `mono` can also refer to monotone, so we don't translate it. -/
  -- ("mono", ["Epi"]),
  ("epimorphisms", ["Monomorphisms"]),
  ("monomorphisms", ["Epimorphisms"]),
  ("terminal", ["Initial"]),
  ("initial", ["Terminal"]),
  ("precomp", ["Postcomp"]),
  ("postcomp", ["Precomp"]),
  ("precompose", ["Postcompose"]),
  ("postcompose", ["Precompose"]),
  ("cone", ["Cocone"]),
  ("cocone", ["Cone"]),
  ("cones", ["Cocones"]),
  ("cocones", ["Cones"]),
  ("fan", ["Cofan"]),
  ("cofan", ["Fan"]),
  ("limit", ["Colimit"]),
  ("colimit", ["Limit"]),
  ("lim", ["Colim"]),
  ("colim", ["Lim"]),
  ("limits", ["Colimits"]),
  ("colimits", ["Limits"]),
  ("product", ["Coproduct"]),
  ("coproduct", ["Product"]),
  ("products", ["Coproducts"]),
  ("coproducts", ["Products"]),
  ("diag", ["Codiag"]),
  ("codiag", ["Diag"]),
  ("pushout", ["Pullback"]),
  ("pullback", ["Pushout"]),
  ("pushouts", ["Pullbacks"]),
  ("pullbacks", ["Pushouts"]),
  ("span", ["Cospan"]),
  ("cospan", ["Span"]),
  ("kernel", ["Cokernel"]),
  ("cokernel", ["Kernel"]),
  ("kernels", ["Cokernels"]),
  ("cokernels", ["Kernels"]),
  ("fork", ["Cofork"]),
  ("cofork", ["Fork"]),
  ("equalizer", ["Coequalizer"]),
  ("coequalizer", ["Equalizer"]),
  ("equalizers", ["Coequalizers"]),
  ("coequalizers", ["Equalizers"]),
  ("equalizes", ["Coequalizes"]),
  ("coequalizes", ["Equalizes"]),
  ("unit", ["Counit"]),
  ("counit", ["Unit"]),
  ("monad", ["Comonad"]),
  ("comonad", ["Monad"]),
  ("monadic", ["Comonadic"]),
  ("comonadic", ["Monadic"]),
  ("kleisli", ["Cokleisli"]),
  ("cokleisli", ["Kleisli"]),
  ("section", ["Retraction"]),
  ("retraction", ["Section"]),
  ("ofπ", ["Ofι"]),
  ("ofι", ["Ofπ"]),
  ("functorπ", ["Functorι"]),
  ("functorι", ["Functorπ"]),
  ("structured", ["Costructured"]),
  ("costructured", ["Structured"]),
  ("filtered", ["Cofiltered"]),
  ("cofiltered", ["Filtered"]),
]

@[inherit_doc GuessName.GuessNameData.abbreviationDict]
def abbreviationDict : Std.HashMap String String := .ofList [
  ("wellFoundedLT", "WellFoundedGT"),
  ("wellFoundedGT", "WellFoundedLT"),
  ("nhdsLT", "NhdsGT"),
  ("nhdsGT", "NhdsLT"),
  ("nhdsLE", "NhdsGE"),
  ("nhdsGE", "NhdsLE"),
  ("relIsoLT", "RelIsoGT"),
  ("relIsoGT", "RelIsoLT"),
  ("succColimit", "SuccLimit"),
  ("predColimit", "PredLimit"),
  ("codirectedOrder", "DirectedOrder"),
  ("directedOrder", "CodirectedOrder"),
  ("galoisInsertion", "GaloisCoinsertion"),
  ("galoisCoinsertion", "GaloisInsertion"),
  ("leftOrdContinuous", "RightOrdContinuous"),
  ("rightOrdContinuous", "LeftOrdContinuous"),
  ("bihimp", "SymmDiff"),
  ("symmDiff", "Bihimp"),
  ("isRightContinuous", "IsLeftContinuous"),
  ("isLeftContinuous", "IsRightContinuous"),
  ("isCadlag", "IsCaglad"),
  ("isCaglad", "IsCadlag"),
  ("leftColim", "RightLim"),
  ("rightColim", "LeftLim"),
  ("colimUnder", "LimUnder"),
  ("convexOn", "ConcaveOn"),
  ("concaveOn", "ConvexOn"),
  ("quasiconvexOn", "QuasiconcaveOn"),
  ("quasiconcaveOn", "QuasiconvexOn"),

  -- Revert translations if they should not happen in certain word combinations:
  ("neTop", "NeBot"),
  ("decidableSucc", "DecidablePred"),
  ("ofSucc", "OfPred"),
  ("maximalAxioms", "MinimalAxioms"),
  ("unitIso", "CounitIso"),
  ("counitIso", "UnitIso"),
]

@[inherit_doc GuessName.GuessNameExt]
initialize guessNameExt : GuessName.GuessNameExt ←
  GuessName.registerGuessNameExt { nameDict, abbreviationDict }

/-- The bundle of environment extensions for `to_dual` -/
def data : TranslateData where
  dontTranslateAttr; translations
  unfoldBoundaries? := some unfoldBoundaries
  attrName := `to_dual
  changeNumeral := false
  isDual := true
  guessNameExt

/-- The `to_dual_insert_cast` attribute is used to tag declarations `foo` that should not be
unfolded in a proof that is translated. Instead, a rewrite with an equality theorem is inserted.
This equality theorem can then be translated by the translation attribute. -/
elab "to_dual_insert_cast" declName:ident " := " valStx:term : command =>
  elabInsertCast declName valStx data

/-- The `to_dual_insert_cast_fun` attribute is used to tag types that should not be unfolded in a
proof that is translated. Instead, a casting function is inserted. This casting function then may be
translated by the translation attribute. -/
elab "to_dual_insert_cast_fun" declName:ident " := " valStx₁:term ", " valStx₂:term : command =>
  elabInsertCastFun declName valStx₁ valStx₂ data

initialize registerBuiltinAttribute {
    name := `to_dual
    descr := "Transport to dual"
    add := fun src stx kind ↦ discard do
      profileitM Exception "to_dual" (← getOptions) do
        addTranslationAttr data src (← elabTranslationAttr src stx) kind
    applicationTime := .afterCompilation
  }

/-- `insert_to_dual_translation name dualName` inserts the translation `name ↔ dualName`
into the `to_dual` dictionary. This is useful for translating namespaces that don't (yet)
have a corresponding translated declaration. -/
elab "insert_to_dual_translation" src:ident tgt:ident : command => do
  translations.add src.getId { translation := tgt.getId }
  translations.add tgt.getId { translation := src.getId }

/-- `to_dual_name_hint src₁ tgt₁, ..., srcₙ tgtₙ` lets `to_dual` translate between the name segments
`srcᵢ` and `tgtᵢ` for the rest of the file current. The name segments should be capitalized. -/
elab "to_dual_name_hint" hints:(ident ident),* : command => do
  for ⟨hint⟩ in hints.getElems do
    guessNameExt.addTranslation ⟨hint[0]⟩ ⟨hint[1]⟩
    guessNameExt.addTranslation ⟨hint[1]⟩ ⟨hint[0]⟩

/--
`to_dual_for src := e` tells `to_dual` to translate the constant `src` to `e`,
where `e` can be an arbitrary expression.
To see the expected type of `e` and/or provide a tactic proof, use `to_dual_for src := by ...`

TODO: this currently doesn't accept the `(dont_translate := ...)`/`(relevant_arg := ...)` syntax.
  This can be added if necessary.
-/
elab tk:"to_dual_for" src:ident " := " tgt:term : command => Command.liftTermElabM do
  let src ← realizeGlobalConstNoOverloadWithInfo src
  withRef tk do
    addTranslationFor data src tgt (dontTranslate := []) (relevantArg? := none)

end Mathlib.Tactic.ToDual
