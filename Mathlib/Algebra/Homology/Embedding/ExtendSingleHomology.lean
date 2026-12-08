/-
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# ...

-/

@[expose] public section

open CategoryTheory HomologicalComplex Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
  {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') {i : ι} {i' : ι'} (h : e.f i = i')
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (X : C)

@[reassoc]
lemma homologyMap_extendSingleIso_hom_singleObjHomologySelfIso_hom :
    homologyMap ((extendSingleIso e X i i' h).hom) i' ≫
      (singleObjHomologySelfIso c' i' X).hom =
    (extendHomologyIso ((single C c i).obj X) e h).hom ≫
      (singleObjHomologySelfIso c i X).hom := by
  sorry

@[reassoc]
lemma singleObjHomologySelfIso_inv_extendHomologyIso_inv :
    (singleObjHomologySelfIso c i X).inv ≫
      (extendHomologyIso ((single C c i).obj X) e h).inv =
    (singleObjHomologySelfIso c' i' X).inv ≫
      homologyMap ((extendSingleIso e X i i' h).inv) i' := by
  simp only [← cancel_mono (homologyMap ((extendSingleIso e X i i' h).hom) i'),
    ← cancel_mono (singleObjHomologySelfIso c' i' X).hom,
    Category.assoc, ← homologyMap_comp_assoc]
  simp [homologyMap_extendSingleIso_hom_singleObjHomologySelfIso_hom]

end ComplexShape.Embedding
