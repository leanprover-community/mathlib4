/-
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Homology of the extension of single complexes

In this file, we obtain compatibilities between the isomorphisms
which compute the homology of single complexes, the isomorphisms
which relate the homology of the extension of such single complexes
by an embedding of complex shapes, and the isomorphism which
shows that the extension of a single complex is isomorphic to
a single complex. The main lemma is
`ComplexShape.Embedding.homologyMap_extendSingleIso_hom_singleObjHomologySelfIso_hom`.

-/

@[expose] public section

open CategoryTheory HomologicalComplex Limits

namespace ComplexShape.Embedding

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
  {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') {i : ι} {i' : ι'} (h : e.f i = i')
  {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C] (X : C)

@[reassoc]
lemma cyclesMap_extendSingleIso_hom_singleObjCyclesSelfIso_hom :
    cyclesMap ((extendSingleIso e X i i' h).hom) i' ≫
      (singleObjCyclesSelfIso c' i' X).hom =
    (extendCyclesIso ((single C c i).obj X) e h).hom ≫
      (singleObjCyclesSelfIso c i X).hom := by
  simp [singleObjCyclesSelfIso_hom, extendSingleIso_hom_f]

@[reassoc]
lemma homologyMap_extendSingleIso_hom_singleObjHomologySelfIso_hom :
    homologyMap ((extendSingleIso e X i i' h).hom) i' ≫
      (singleObjHomologySelfIso c' i' X).hom =
    (extendHomologyIso ((single C c i).obj X) e h).hom ≫
      (singleObjHomologySelfIso c i X).hom := by
  simp [← cancel_epi (HomologicalComplex.homologyπ _ _),
    cyclesMap_extendSingleIso_hom_singleObjCyclesSelfIso_hom]

@[reassoc]
lemma singleObjOpcyclesSelfIso_hom_opcyclesMap_extendSingleIso_inv :
    (singleObjOpcyclesSelfIso c' i' X).hom ≫
      opcyclesMap ((extendSingleIso e X i i' h).inv) i' =
    (singleObjOpcyclesSelfIso c i X).hom ≫
      (extendOpcyclesIso ((single C c i).obj X) e h).inv := by
  simp [singleObjOpcyclesSelfIso_hom, extendSingleIso_inv_f]

@[reassoc]
lemma singleObjHomologySelfIso_inv_homologyMap_extendSingleIso_inv :
    (singleObjHomologySelfIso c' i' X).inv ≫
      homologyMap ((extendSingleIso e X i i' h).inv) i' =
    (singleObjHomologySelfIso c i X).inv ≫
      (extendHomologyIso ((single C c i).obj X) e h).inv := by
  simp [← cancel_mono (HomologicalComplex.homologyι _ _),
    singleObjOpcyclesSelfIso_hom_opcyclesMap_extendSingleIso_inv ]

end ComplexShape.Embedding
