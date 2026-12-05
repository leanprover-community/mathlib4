import Mathlib.Tactic.Simps.Generalized
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-! # Tests for `simps!!` with `to_dual`

`@[to_dual (attr := simps_proj …)]` registers a declaration and its dual, exchanging `comp` and
`precomp`; `initialize_simps_projections!!` also declares the dual replacements; and
`@[to_dual (attr := simps!!)]` generates the lemmas of a declaration and of its dual, as
translations of each other.

The registrations used here are those in Mathlib, in the `to_dual` attributes of
`PullbackCone.fst`, `pullback.fst`, `pullback.lift`, `pullback.Simps.eta`, ….
-/

open CategoryTheory Limits

namespace SimpsGenToDualTest

-- registering a declaration again is an error
/-- error: `simps_proj`: pullback.fst is already registered -/
#guard_msgs in
attribute [local simps_proj comp (attr := reassoc (attr := simp))] pullback.fst

-- but stating the replacements again (here, their duals) is harmless
initialize_simps_projections!! PushoutCocone (ι → inl inr)

/-- error: `simps_eta`: pullback.Simps.eta is already registered -/
#guard_msgs in
attribute [simps_eta] pullback.Simps.eta

variable {C : Type*} [Category* C]

-- the dual registrations have the dual kinds
open Lean in
run_meta do
  let m := (Simps.Gen.projExt.getState (← getEnv)).2
  for (n, k) in [(``pullback.fst, Simps.Gen.ProjKind.comp), (``pushout.inl, .precomp),
      (``pullback.lift, .precomp), (``pushout.desc, .comp),
      (``PullbackCone.fst, .direct), (``PushoutCocone.inl, .direct)] do
    let some g := m.find? n | throwError "{n} is not registered"
    unless g.kind == k do throwError "{n} has the wrong kind"
  let h := Simps.Gen.hideExt.getState (← getEnv)
  unless h.getD ``PushoutCocone.inr #[] == #[`ι] do throwError "`ι` is not replaced"

/-! ### Definitions -/

variable {X Y Z : C}

/-- A pullback cone, and its dual. -/
@[to_dual (attr := simps!!) /-- A pushout cocone. -/]
def cone {f : X ⟶ Z} {g : Y ⟶ Z} {W : C} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) :
    PullbackCone f g :=
  PullbackCone.mk a b w

/-- An isomorphism between pullbacks, and its dual. -/
@[to_dual (attr := simps!!) pushoutSwap /-- An isomorphism between pushouts. -/]
noncomputable def swap {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] [HasPullback g f] :
    pullback f g ≅ pullback g f :=
  pullbackSymmetry f g

/-! ### The generated lemmas -/

section
variable {f : X ⟶ Z} {g : Y ⟶ Z} {W : C} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g)

example : (cone a b w).fst = a := cone_fst a b w
#guard_msgs (drop error) in #check cone_π_app

variable [HasPullback f g] [HasPullback g f]

example : swap.hom ≫ pullback.fst g f = pullback.snd f g := swap_hom_fst
example : pullback.lift a b w ≫ swap.hom = pullback.lift b a w.symm := swap_lift_hom a b w
end

section
variable {f : X ⟶ Y} {g : X ⟶ Z} {W : C} (a : Y ⟶ W) (b : Z ⟶ W) (w : f ≫ a = g ≫ b)

example : (cocone a b w).inl = a := cocone_inl a b w
#guard_msgs (drop error) in #check cocone_ι_app

variable [HasPushout f g] [HasPushout g f]

example : pushout.inl f g ≫ pushoutSwap.hom = pushout.inr g f := pushoutSwap_inl_hom
example : pushoutSwap.hom ≫ pushout.desc b a w.symm = pushout.desc a b w :=
  pushoutSwap_hom_desc b a w.symm
end

/-! ### The translations -/

open Lean in
run_meta do
  for (src, tgt) in [(``cone_fst, ``cocone_inl), (``cone_pt, ``cocone_pt),
      (``swap_hom_fst, ``pushoutSwap_inl_inv), (``swap_lift_hom, ``pushoutSwap_inv_desc)] do
    let some tgt' := Mathlib.Tactic.Translate.findTranslationName? (← getEnv)
      Mathlib.Tactic.ToDual.data src | throwError "{src} has no translation"
    unless tgt' == tgt do throwError "{src} is translated to {tgt'}, not {tgt}"

/-! ### Asking for specific lemmas

The lemmas asked for are those of the original declaration: the dual declaration gets their
translations. -/

/-- See `swap`. -/
@[to_dual (attr := simps!! hom_fst) pushoutSwap' /-- See `pushoutSwap`. -/]
noncomputable def swap' {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] [HasPullback g f] :
    pullback f g ≅ pullback g f :=
  pullbackSymmetry f g

/-- See `swap`. -/
@[to_dual (attr := simps!! hom) pushoutSwap'' /-- See `pushoutSwap`. -/]
noncomputable def swap'' {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] [HasPullback g f] :
    pullback f g ≅ pullback g f :=
  pullbackSymmetry f g

/-- See `cone`. -/
@[to_dual (attr := simps!! π_app pt) /-- See `cocone`. -/]
def cone' {f : X ⟶ Z} {g : Y ⟶ Z} {W : C} (a : W ⟶ X) (b : W ⟶ Y) (w : a ≫ f = b ≫ g) :
    PullbackCone f g :=
  PullbackCone.mk a b w

-- only these
#guard_msgs (drop error) in #check pushoutSwap'_inl_hom
#guard_msgs (drop error) in #check pushoutSwap''_hom
#guard_msgs (drop error) in #check cocone'_inl

/-! ### Translated options

The declarations in `notUnfold` are translated. -/

/-- A map between pullbacks. -/
@[to_dual poMap /-- A map between pushouts. -/]
noncomputable def pbMap (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] [HasPullback g f] :
    pullback f g ⟶ pullback g f :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _) (pullback.condition).symm

/-- See `pbMap`. -/
@[to_dual (attr := simps!! (notUnfold := [``pbMap])) poMap' /-- See `poMap`. -/]
noncomputable def pbMap' {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] [HasPullback g f] :
    pullback f g ⟶ pullback g f :=
  pbMap f g

section
variable {f : Z ⟶ X} {g : Z ⟶ Y} [HasPushout f g] [HasPushout g f]
example : pushout.inl g f ≫ poMap' = pushout.inl g f ≫ poMap f g := inl_poMap'
end

/-! ### Tautologies for one of the declarations

When a lemma is a tautology for one declaration only, the translation of the lemma for the other
one is generated instead. Here, a `simp` lemma without a dual folds `pushoutMap f g` (resp.
`pbMap f g`) back. -/

/-- See `pbTaut`. -/
noncomputable def poTaut {f : Z ⟶ X} {g : Z ⟶ Y} [HasPushout f g] [HasPushout g f] :
    pushout g f ⟶ pushout f g :=
  poMap f g

@[simp] lemma poMap_eq_poTaut {f : Z ⟶ X} {g : Z ⟶ Y} [HasPushout f g] [HasPushout g f] :
    poMap f g = poTaut := rfl

/-- `pbMap`. -/
@[to_dual existing (attr := simps!!) poTaut]
noncomputable def pbTaut {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] [HasPullback g f] :
    pullback f g ⟶ pullback g f :=
  pbMap f g

/-- `pbMap`. -/
noncomputable def pbTaut' {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] [HasPullback g f] :
    pullback f g ⟶ pullback g f :=
  pbMap f g

@[simp] lemma pbMap_eq_pbTaut' {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] [HasPullback g f] :
    pbMap f g = pbTaut' := rfl

/-- See `pbTaut'`. -/
noncomputable def poTaut' {f : Z ⟶ X} {g : Z ⟶ Y} [HasPushout f g] [HasPushout g f] :
    pushout g f ⟶ pushout f g :=
  poMap f g

#guard_msgs in
attribute [to_dual existing (attr := simps!!) poTaut'] pbTaut'

section
variable {f : Z ⟶ X} {g : Z ⟶ Y} [HasPushout f g] [HasPushout g f]
example : pushout.inl g f ≫ poTaut = pushout.inr f g := inl_poTaut
example {W : C} (h : X ⟶ W) (k : Y ⟶ W) (w : f ≫ h = g ≫ k) :
    poTaut ≫ pushout.desc h k w = pushout.desc k h w.symm :=
  poTaut_desc h k w
-- the translations get the attributes of the lemmas
example {W : C} (h : X ⟶ W) (k : Y ⟶ W) (w : f ≫ h = g ≫ k) :
    pushout.inl g f ≫ poTaut ≫ pushout.desc h k w = k := by simp
end

section
variable {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] [HasPullback g f]
example : pbTaut' ≫ pullback.fst g f = pullback.snd f g := pbTaut'_fst
example {W : C} (h : W ⟶ X) (k : W ⟶ Y) (w : h ≫ f = k ≫ g) :
    pullback.lift h k w ≫ pbTaut' = pullback.lift k h w.symm :=
  lift_pbTaut' h k w
example {W : C} (h : W ⟶ X) (k : W ⟶ Y) (w : h ≫ f = k ≫ g) :
    pullback.lift h k w ≫ pbTaut' ≫ pullback.fst g f = k := by simp
end

/-! ### The translations -/

open Lean in
run_meta do
  for (src, tgt) in [(``swap'_hom_fst, ``pushoutSwap'_inl_inv), (``swap''_hom, ``pushoutSwap''_inv),
      (``cone'_π_app, ``cocone'_ι_app), (``cone'_pt, ``cocone'_pt),
      (``pbMap'_fst, ``inl_poMap'), (``pbTaut_fst, ``inl_poTaut), (``lift_pbTaut, ``poTaut_desc),
      (``pbTaut'_fst, ``inl_poTaut'), (``lift_pbTaut', ``poTaut'_desc)] do
    let some tgt' := Mathlib.Tactic.Translate.findTranslationName? (← getEnv)
      Mathlib.Tactic.ToDual.data src | throwError "{src} has no translation"
    unless tgt' == tgt do throwError "{src} is translated to {tgt'}, not {tgt}"
  -- not a translation, because of associativity: as for `reassoc` lemmas, both get auxiliary
  -- translations
  for n in [``lift_pbMap', ``poMap'_desc] do
    let some tgt := Mathlib.Tactic.Translate.findTranslationName? (← getEnv)
      Mathlib.Tactic.ToDual.data n | throwError "{n} has no translation"
    unless tgt.isInternalDetail do throwError "{n} is translated to {tgt}"

end SimpsGenToDualTest
