/-
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Topology.Sheaves.LocalPredicate

import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Skyscraper

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Sheafification of presheaves on topological spaces

This file introduces short-hands for sheafification of sheaves on topological spaces, and proves
properties specific to this case.
-/

@[expose] public section

assert_not_exists CommRingCat

universe v u

noncomputable section

open TopCat Opposite TopologicalSpace CategoryTheory

variable {X : TopCat.{v}}

namespace TopCat.Presheaf

section

variable {C : Type u} [Category.{v} C] [HasWeakSheafify (Opens.grothendieckTopology X) C]

/-- The sheafification of a presheaf on a topological space as a presheaf. -/
def sheafify (F : Presheaf C X) : Presheaf C X :=
  (CategoryTheory.sheafify (Opens.grothendieckTopology X) F)

lemma sheafifyIsSheaf (F : Presheaf C X) : IsSheaf (sheafify F) :=
  CategoryTheory.Presheaf.sheafify_isSheaf _ F

/-- The comparison morphism from a presheaf to its sheafification. -/
def toSheafify (F : Presheaf C X) : F ⟶ F.sheafify :=
  (CategoryTheory.toSheafify (Opens.grothendieckTopology X) F)

end

section ToDeprecate

variable (F : Presheaf (Type v) X)

namespace Sheafify

/--
The prelocal predicate on functions into the stalks, asserting that the function is equal to a germ.
-/
@[deprecated "Intermediate to deprecated definition of `sheafify`." (since := "2026-12-03")]
def isGerm : PrelocalPredicate fun x => F.stalk x where
  pred {U} f := ∃ g : F.obj (op U), ∀ x : U, f x = F.germ U x.val x.property g
  res := fun i _ ⟨g, p⟩ =>
    ⟨F.map i.op g, fun x ↦ (p (i x)).trans (F.germ_res_apply i x x.property g).symm⟩

/-- The local predicate on functions into the stalks,
asserting that the function is locally equal to a germ.
-/
@[deprecated "Intermediate to deprecated definition of `sheafify`." (since := "2026-12-03")]
def isLocallyGerm : LocalPredicate fun x => F.stalk x :=
  (isGerm F).sheafify

end Sheafify

/-- The sheafification of a `Type`-valued presheaf, defined as the functions into the stalks which
are locally equal to germs.
-/
@[deprecated "Use `sheafify` instead, which is derived from the general site-theoretic definition."
(since := "2026-12-03")]
def sheafify' : Sheaf (Type v) X :=
  subsheafToTypes (Sheafify.isLocallyGerm F)

/-- The morphism from a presheaf to its sheafification,
sending each section to its germs.
(This forms the unit of the adjunction.)
-/
@[deprecated "Use `toSheafify` instead, which is derived from the general site-theoretic
definition." (since := "2026-12-03")]
def toSheafify' : F ⟶ F.sheafify'.obj where
  app U := ↾fun f ↦ ⟨fun x => F.germ _ x x.property f, PrelocalPredicate.sheafifyOf
    ⟨f, fun x => rfl⟩⟩
  naturality U U' f := by
    ext x
    apply Subtype.ext -- Porting note (https://github.com/leanprover-community/mathlib4/issues/11041): Added `apply`
    ext ⟨u, m⟩
    exact germ_res_apply F f.unop u m x

/-- The natural morphism from the stalk of the sheafification to the original stalk.
In `sheafifyStalkIso` we show this is an isomorphism.
-/
@[deprecated "Use `(stalkFunctor C p₀).map (toSheafify 𝓕)` instead." (since := "2026-12-03")]
def stalkToFiber (x : X) : F.sheafify'.presheaf.stalk x ⟶ F.stalk x :=
  TopCat.stalkToFiber (Sheafify.isLocallyGerm F) x

@[deprecated "This theorem is deprecated in favour of `stalkFunctor_map_unit_toSheafify_isIso`."
(since := "2026-12-03")]
theorem stalkToFiber_surjective (x : X) : Function.Surjective (F.stalkToFiber x) := by
  apply TopCat.stalkToFiber_surjective
  intro t
  obtain ⟨U, m, s, rfl⟩ := F.exists_germ_eq t
  use ⟨U, m⟩
  fconstructor
  · exact fun y => F.germ _ _ y.property s
  · exact ⟨PrelocalPredicate.sheafifyOf ⟨s, fun _ => rfl⟩, rfl⟩

@[deprecated "This theorem is deprecated in favour of `stalkFunctor_map_unit_toSheafify_isIso`."
(since := "2026-12-03")]
theorem stalkToFiber_injective (x : X) : Function.Injective (F.stalkToFiber x) := by
  apply TopCat.stalkToFiber_injective
  intro U V fU hU fV hV e
  rcases hU ⟨x, U.property⟩ with ⟨U', mU, iU, gU, wU⟩
  rcases hV ⟨x, V.property⟩ with ⟨V', mV, iV, gV, wV⟩
  have wUx := wU ⟨x, mU⟩
  dsimp at wUx; rw [wUx] at e; clear wUx
  have wVx := wV ⟨x, mV⟩
  dsimp at wVx; rw [wVx] at e; clear wVx
  rcases F.germ_eq x mU mV gU gV e with ⟨W, mW, iU', iV', (e' : F.map iU'.op gU = F.map iV'.op gV)⟩
  use ⟨W ⊓ (U' ⊓ V'), ⟨mW, mU, mV⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · change W ⊓ (U' ⊓ V') ⟶ U.val
    exact Opens.infLERight _ _ ≫ Opens.infLELeft _ _ ≫ iU
  · change W ⊓ (U' ⊓ V') ⟶ V.val
    exact Opens.infLERight _ _ ≫ Opens.infLERight _ _ ≫ iV
  · intro w
    specialize wU ⟨w.val, w.property.2.1⟩
    specialize wV ⟨w.val, w.property.2.2⟩
    refine wU.trans <| .trans ?_ wV.symm
    rw [← F.germ_res iU' w w.property.1, ← F.germ_res iV' w w.property.1,
      CategoryTheory.types_comp_apply, CategoryTheory.types_comp_apply, e']

/-- The isomorphism between a stalk of the sheafification and the original stalk.
-/
@[deprecated "This theorem is deprecated in favour of `stalkFunctor_map_unit_toSheafify_isIso`."
(since := "2026-12-03")]
def sheafifyStalkIso (x : X) : F.sheafify'.presheaf.stalk x ≅ F.stalk x :=
  (Equiv.ofBijective _ ⟨stalkToFiber_injective _ _, stalkToFiber_surjective _ _⟩).toIso

end ToDeprecate

section StalkFunctorIso

variable (p₀ : X) (C : Type u) [Category.{v} C] [Limits.HasColimits C]
  [Limits.HasTerminal C] (𝓕 : Presheaf C X) [HasWeakSheafify (Opens.grothendieckTopology X) C]

/-- Given a presheaf `𝓕`, the induced map on stalks of `CategoryTheory.toSheafify`, `𝓕ₓ ⟶ 𝓕⁺ₓ`,
is an isomorphism -/
theorem stalkFunctor_map_unit_toSheafify_isIso :
    IsIso ((stalkFunctor C p₀).map (toSheafify 𝓕)) := by
  classical
  exact Adjunction.isIso_map_unit_of_isLeftAdjoint_comp (sheafificationAdjunction _ C)
    (skyscraperSheafForgetAdjunction p₀)

end StalkFunctorIso

end TopCat.Presheaf
