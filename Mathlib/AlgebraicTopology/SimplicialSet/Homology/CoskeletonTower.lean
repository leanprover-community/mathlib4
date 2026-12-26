/-
Copyright (c) 2026 youbananapeel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: youbananapeel
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Homology of the coskeleton tower

The unit into the `r`-coskeleton is invertible in simplicial degrees at most `r`.
Thus the map on degree `n` homology is invertible for `n < r`, since computing
boundaries uses chains in degree `n + 1`.

* `SSet.coskCone` is the canonical cone over the coskeleta of a simplicial set.
* `SSet.isLimitHomologyCoskCone` shows that applying simplicial homology to
  this cone gives a limit cone.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe w v u

namespace SSet

variable (X : SSet.{w})

lemma isIso_coskAdj_unit_app (r : ℕ) (a : SimplexCategoryᵒᵖ) (h : a.unop.len ≤ r) :
    IsIso (((coskAdj r).unit.app X).app a) := by
  have : IsIso ((truncation r).map ((coskAdj r).unit.app X)) := by
    rw [IsIso.eq_inv_of_inv_hom_id ((coskAdj r).left_triangle_components X)]
    infer_instance
  exact inferInstanceAs (IsIso (((truncation r).map ((coskAdj r).unit.app X)).app
    (op ⟨a.unop, h⟩)))

lemma isIso_truncation_unit_succ (r : ℕ) :
    IsIso ((truncation r).map ((coskAdj (r + 1)).unit.app X)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro a
  exact isIso_coskAdj_unit_app X _ (op a.unop.obj) (Nat.le.step a.unop.property)

/-- The map from the next coskeleton obtained by restricting the unit to degrees ≤ `r`. -/
def coskTransition (r : ℕ) : (cosk (r + 1)).obj X ⟶ (cosk r).obj X :=
  have := isIso_truncation_unit_succ X r
  (coskAdj r).homEquiv _ _ (inv ((truncation r).map ((coskAdj (r + 1)).unit.app X)))

@[reassoc (attr := simp)]
lemma unit_coskTransition (r : ℕ) :
    (coskAdj (r + 1)).unit.app X ≫ coskTransition X r = (coskAdj r).unit.app X := by
  have := isIso_truncation_unit_succ X r
  unfold coskTransition
  rw [← Adjunction.homEquiv_naturality_left, IsIso.hom_inv_id]
  exact (coskAdj r).homEquiv_id X

/-- The inverse sequence of coskeleta. -/
def coskTower : ℕᵒᵖ ⥤ SSet.{w} :=
  Functor.ofOpSequence (X := fun r ↦ (cosk r).obj X) X.coskTransition

/-- The canonical cone from a simplicial set to its coskeleta. -/
def coskCone : Cone (X.coskTower) where
  pt := X
  π := NatTrans.ofOpSequence (fun r ↦ (coskAdj r).unit.app X) (by
    intro r
    simp only [coskTower, Functor.const_obj_map, Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.id_comp _).trans (unit_coskTransition X r).symm)

/-- A functor stabilizes on the tower if it inverts all sufficiently high units. -/
lemma coskTower_eventuallyConstant {D : Type*} [Category* D] (F : SSet.{w} ⥤ D)
    (N : ℕ) (h : ∀ r ≥ N, IsIso (F.map ((coskAdj r).unit.app X))) :
    (X.coskTower ⋙ F).IsEventuallyConstantTo (op N) := by
  intro i f
  let c := F.mapCone X.coskCone
  have : IsIso (c.π.app i) := h i.unop (leOfHom f.unop)
  have : IsIso (c.π.app (op N)) := h N le_rfl
  exact IsIso.of_isIso_fac_left (c.w f)

/-- Every simplicial set is the limit of its coskeleta. -/
def isLimitCoskCone : IsLimit X.coskCone := by
  apply evaluationJointlyReflectsLimits
  intro a
  let F := (evaluation SimplexCategoryᵒᵖ (Type w)).obj a
  have : IsIso ((F.mapCone X.coskCone).π.app (op a.unop.len)) :=
    isIso_coskAdj_unit_app X _ a le_rfl
  exact (X.coskTower_eventuallyConstant F a.unop.len
    (fun r h ↦ isIso_coskAdj_unit_app X r a h)).isLimitOfIsIso (F.mapCone X.coskCone)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

lemma isIso_chainComplexMap_cosk_unit (r n : ℕ) (h : n ≤ r) :
    IsIso ((chainComplexMap ((coskAdj r).unit.app X) R).f n) := by
  have := isIso_coskAdj_unit_app X r (op ⦋n⦌) h
  exact inferInstanceAs (IsIso ((sigmaConst.obj R).map (((coskAdj r).unit.app X).app
    (op ⦋n⦌))))

variable [CategoryWithHomology C]

lemma isIso_homologyMap_cosk_unit (r n : ℕ) (h : n < r) :
    IsIso (SSet.homologyMap ((coskAdj r).unit.app X) R n) := by
  let m := chainComplexMap ((coskAdj r).unit.app X) R
  let s := (HomologicalComplex.shortComplexFunctor _ _ n).map m
  have : IsIso s.τ₁ := isIso_chainComplexMap_cosk_unit X R r
    ((ComplexShape.down ℕ).prev n) (by simp; omega)
  have : IsIso s.τ₂ := isIso_chainComplexMap_cosk_unit X R r n h.le
  have : IsIso s.τ₃ := isIso_chainComplexMap_cosk_unit X R r
    ((ComplexShape.down ℕ).next n) (by cases n <;> simp; omega)
  exact inferInstanceAs (IsIso (ShortComplex.homologyMap s))

/-- Homology of the coskeleton tower stabilizes at stage `n + 1` in degree `n`. -/
theorem homology_cosk_eventuallyConstant (n : ℕ) :
    (X.coskTower ⋙ homologyFunctor R n).IsEventuallyConstantTo
      (op (n + 1)) :=
  X.coskTower_eventuallyConstant _ _ fun r h ↦ isIso_homologyMap_cosk_unit X R r n h

/-- The homology of `X` is the inverse limit of the homologies of its coskeleta. -/
def isLimitHomologyCoskCone (n : ℕ) :
    IsLimit ((homologyFunctor R n).mapCone X.coskCone) := by
  have : IsIso (((homologyFunctor R n).mapCone X.coskCone).π.app (op (n + 1))) :=
    isIso_homologyMap_cosk_unit X R (n + 1) n (Nat.lt_succ_self n)
  exact (homology_cosk_eventuallyConstant X R n).isLimitOfIsIso _

/-- Simplicial homology preserves the limit of the coskeleton tower. -/
theorem preservesLimit_homologyFunctor_coskTower (n : ℕ) :
    PreservesLimit X.coskTower (homologyFunctor R n) :=
  preservesLimit_of_preserves_limit_cone X.isLimitCoskCone (X.isLimitHomologyCoskCone R n)

end SSet
