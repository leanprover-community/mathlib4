/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FullSubcategory

set_option doc.verso.suggestions false

/-!
# Properties of objects that are closed under finite limits

In this file, we introduce a typeclass `IsClosedUnderFiniteLimits`
saying that a property of objects `P : ObjectProperty C` of a category `C`
is closed under finite limits. The dual definition `IsClosedUnderFiniteLimits`
is also introduced.
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type*} [Category* C] (P : ObjectProperty C)

/-- A typeclass expressing that a property of objects is closed under finite limits. -/
class IsClosedUnderFiniteLimits : Prop where
  isClosedUnderLimitsOfShape (J : Type) [SmallCategory J] [FinCategory J] :
    P.IsClosedUnderLimitsOfShape J := by intros; infer_instance

namespace IsClosedUnderFiniteLimits

attribute [instance] isClosedUnderLimitsOfShape

variable [P.IsClosedUnderFiniteLimits]

instance : P.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape X _ := by
    have := Fintype.ofFinite X
    infer_instance

variable [HasFiniteLimits C]

instance : HasFiniteLimits P.FullSubcategory where
  out _ _ _ := inferInstance

instance : PreservesFiniteLimits P.ι where
  preservesFiniteLimits _ _ _ := inferInstance

end IsClosedUnderFiniteLimits

lemma IsClosedUnderFiniteLimits.of_finiteProducts_of_equalizers [HasFiniteProducts C]
    [HasEqualizers C] [P.IsClosedUnderFiniteProducts]
    [P.IsClosedUnderLimitsOfShape WalkingParallelPair] : P.IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape J _ _ := by
    have := IsClosedUnderBinaryProducts.closedUnderIsomorphisms P
    refine ⟨fun X ⟨pres, hpres⟩ ↦ ?_⟩
    refine P.prop_of_iso ((limitConeOfEqualizerAndProduct pres.diag).isLimit.conePointUniqueUpToIso
      pres.isLimit) (P.prop_limit (parallelPair _ _) ?_)
    rintro (_ | _) <;> exact P.prop_limit _ fun _ ↦ hpres _

/-- A typeclass expressing that a property of objects is closed under finite colimits. -/
class IsClosedUnderFiniteColimits : Prop where
  isClosedUnderColimitsOfShape (J : Type) [SmallCategory J] [FinCategory J] :
    P.IsClosedUnderColimitsOfShape J := by intros; infer_instance

namespace IsClosedUnderFiniteColimits

attribute [instance] isClosedUnderColimitsOfShape

variable [P.IsClosedUnderFiniteColimits]

instance : P.IsClosedUnderFiniteCoproducts where
  isClosedUnderColimitsOfShape X _ := by
    have := Fintype.ofFinite X
    infer_instance

variable [HasFiniteColimits C]

instance : HasFiniteColimits P.FullSubcategory where
  out _ _ _ := inferInstance

instance : PreservesFiniteColimits P.ι where
  preservesFiniteColimits _ _ _ := inferInstance

end IsClosedUnderFiniteColimits

lemma IsClosedUnderFiniteColimits.of_finiteCoproducts_of_coequalizers [HasFiniteCoproducts C]
    [HasCoequalizers C] [P.IsClosedUnderFiniteCoproducts]
    [P.IsClosedUnderColimitsOfShape WalkingParallelPair] : P.IsClosedUnderFiniteColimits where
  isClosedUnderColimitsOfShape J _ _ := by
    have := IsClosedUnderBinaryCoproducts.closedUnderIsomorphisms P
    refine ⟨fun X ⟨pres, hpres⟩ ↦ ?_⟩
    refine P.prop_of_iso ((colimitCoconeOfCoequalizerAndCoproduct
      pres.diag).isColimit.coconePointUniqueUpToIso pres.isColimit)
      (P.prop_colimit (parallelPair _ _) ?_)
    rintro (_ | _) <;> exact P.prop_colimit _ fun _ ↦ hpres _

end CategoryTheory.ObjectProperty
