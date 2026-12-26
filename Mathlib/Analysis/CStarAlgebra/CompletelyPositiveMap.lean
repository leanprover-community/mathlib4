/-
Copyright (c) 2025 Frédéric Dupuis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frédéric Dupuis
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Algebra.Order.Module.PositiveLinearMap

/-! # Completely positive maps

A linear map `φ : A₁ →ₗ[ℂ] A₂` (where `A₁` and `A₂` are C⋆-algebras) is called
_completely positive (CP)_ if `CStarMatrix.map (Fin k) (Fin k) φ` (i.e. applying `φ` to all
entries of a k × k matrix) is also positive for every `k : ℕ`.

This file defines completely positive maps and develops their basic API.

## Main results

* `NonUnitalStarAlgHomClass.instCompletelyPositiveMapClass`: Non-unital star algebra
  homomorphisms are completely positive.

## Notation

* `A₁ →CP A₂` denotes the type of CP maps from `A₁` to `A₂`. This notation is scoped to
  `CStarAlgebra`.

## Implementation notes

The morphism class `CompletelyPositiveMapClass` is designed to be part of the order hierarchy,
and only includes the order property; linearity is not mentioned at all. It is therefore meant
to be used in conjunction with `LinearMapClass`. This is meant to avoid mixing order and algebra
as much as possible.
-/

@[expose] public section

open scoped CStarAlgebra

/--
A linear map `φ : A₁ →ₗ[ℂ] A₂`  is called _completely positive (CP)_ if
`CStarMatrix.map (Fin k) (Fin k) φ` (i.e. applying `φ` to all entries of a k × k matrix) is also
positive for every `k ∈ ℕ`.

Note that `Fin k` here is hardcoded to avoid having to quantify over types and introduce a new
universe parameter. See `CompletelyPositiveMap.map_cstarMatrix_nonneg` for a version of the
property that holds for matrices indexed by any finite type.
-/
structure CompletelyPositiveMap (A₁ : Type*) (A₂ : Type*) [NonUnitalCStarAlgebra A₁]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₁] [PartialOrder A₂] [StarOrderedRing A₁]
    [StarOrderedRing A₂] extends A₁ →ₗ[ℂ] A₂ where
  map_cstarMatrix_nonneg' (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A₁) (hM : 0 ≤ M) :
      0 ≤ M.map toFun

/--
A linear map `φ : A₁ →ₗ[ℂ] A₂`  is called _completely positive (CP)_ if
`CStarMatrix.map (Fin k) (Fin k) φ` (i.e. applying `φ` to all entries of a k × k matrix) is also
positive for every `k ∈ ℕ`.

Note that `Fin k` here is hardcoded to avoid having to quantify over types and introduce a new
universe parameter. See `CompletelyPositiveMap.map_cstarMatrix_nonneg` for a version of the
property that holds for matrices indexed by any finite type.
-/
class CompletelyPositiveMapClass (F : Type*) (A₁ : Type*) (A₂ : Type*)
    [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [PartialOrder A₁]
    [PartialOrder A₂] [StarOrderedRing A₁] [StarOrderedRing A₂] [FunLike F A₁ A₂] where
  map_cstarMatrix_nonneg' (φ : F) (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A₁) (hM : 0 ≤ M) :
    0 ≤ M.map φ

/-- Notation for a `CompletelyPositiveMap`. -/
scoped[CStarAlgebra] notation:25 A₁ " →CP " A₂:0 => CompletelyPositiveMap A₁ A₂

namespace CompletelyPositiveMapClass

variable {F A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁]
  [NonUnitalCStarAlgebra A₂] [PartialOrder A₁] [PartialOrder A₂] [StarOrderedRing A₁]
  [StarOrderedRing A₂] [FunLike F A₁ A₂] [LinearMapClass F ℂ A₁ A₂]

/-- Reinterpret an element of a type of completely positive maps as a completely positive linear
  map. -/
protected def _root_.CompletelyPositiveMap.ofClass [CompletelyPositiveMapClass F A₁ A₂] (f : F) :
    A₁ →CP A₂ :=
  { (f : A₁ →ₗ[ℂ] A₂) with
    map_cstarMatrix_nonneg' := CompletelyPositiveMapClass.map_cstarMatrix_nonneg' f }

@[deprecated (since := "2026-11-22")] alias toCompletelyPositiveLinearMap :=
  CompletelyPositiveMap.ofClass

set_option backward.isDefEq.respectTransparency false in
open CStarMatrix in
/-- Linear maps which are completely positive are order homomorphisms (i.e., positive maps). -/
lemma _root_.OrderHomClass.of_map_cstarMatrix_nonneg
    (h : ∀ (φ : F) (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A₁), 0 ≤ M → 0 ≤ M.map φ) :
    OrderHomClass F A₁ A₂ := .of_addMonoidHom <| by
  intro φ a ha
  simpa using! map_nonneg (toOneByOne (Fin 1) ℂ A₂).symm <|
    h φ 1 _ <| map_nonneg (toOneByOne (Fin 1) ℂ A₁) ha

instance [CompletelyPositiveMapClass F A₁ A₂] : OrderHomClass F A₁ A₂ :=
  .of_map_cstarMatrix_nonneg CompletelyPositiveMapClass.map_cstarMatrix_nonneg'

open CStarMatrix in
/-- The defining property of completely positive maps, for matrices indexed by any finite type. -/
lemma map_cstarMatrix_nonneg {n : Type*} [Fintype n] [CompletelyPositiveMapClass F A₁ A₂] (φ : F)
    (M : CStarMatrix n n A₁) (hM : 0 ≤ M) : 0 ≤ M.map φ := by
  let k := Fintype.card n
  let e := Fintype.equivFinOfCardEq (rfl : Fintype.card n = k)
  have hmain : 0 ≤ (reindexₐ ℂ A₁ e M).mapₗ (φ : A₁ →ₗ[ℂ] A₂) := by
    simp only [mapₗ, LinearMap.coe_ofClass, LinearMap.coe_mk, AddHom.coe_mk]
    exact CompletelyPositiveMapClass.map_cstarMatrix_nonneg' _ k _ (map_nonneg _ hM)
  rw [← mapₗ_reindexₐ] at hmain
  simpa [reindexₐ_symm] using map_nonneg (reindexₐ ℂ A₂ e).symm hmain

@[deprecated (since := "2026-12-26")] alias _root_.CompletelyPositiveMap.map_cstarMatrix_nonneg :=
  CompletelyPositiveMapClass.map_cstarMatrix_nonneg

end CompletelyPositiveMapClass

namespace CompletelyPositiveMap

variable {A₁ A₂ A₃ A₄ : Type*}
  [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra A₃]
  [NonUnitalCStarAlgebra A₄]
  [PartialOrder A₁] [PartialOrder A₂] [PartialOrder A₃] [PartialOrder A₄]
  [StarOrderedRing A₁] [StarOrderedRing A₂] [StarOrderedRing A₃] [StarOrderedRing A₄]

@[macro_inline]
instance : FunLike (A₁ →CP A₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    apply DFunLike.coe_injective
    exact h

initialize_simps_projections CompletelyPositiveMap (toFun → apply, as_prefix toLinearMap)

@[ext]
protected lemma ext {f g : A₁ →CP A₂} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

instance : LinearMapClass (A₁ →CP A₂) ℂ A₁ A₂ where
  map_add f := map_add f.toLinearMap
  map_smulₛₗ f := map_smulₛₗ f.toLinearMap

instance : CompletelyPositiveMapClass (A₁ →CP A₂) A₁ A₂ where
  map_cstarMatrix_nonneg' f := f.map_cstarMatrix_nonneg'

@[simp]
protected lemma coe_ofClass {F : Type*} [FunLike F A₁ A₂] [LinearMapClass F ℂ A₁ A₂]
    [CompletelyPositiveMapClass F A₁ A₂] (f : F) :
    ⇑(CompletelyPositiveMap.ofClass f) = f := rfl

@[simp]
lemma coe_toLinearMap (f : A₁ →CP A₂) : (f.toLinearMap : A₁ → A₂) = f := rfl

variable (A₁) in
/-- The identity bundled as a CP map. -/
protected def id : A₁ →CP A₁ :=
  { LinearMap.id with
    map_cstarMatrix_nonneg' k M hM := by simp [hM] }

open CompletelyPositiveMapClass in
/-- The composition of two CP maps, as a CP map. -/
@[simps!]
protected def comp (f : A₂ →CP A₃) (g : A₁ →CP A₂) : A₁ →CP A₃ :=
  { LinearMap.comp f.toLinearMap g.toLinearMap with
    map_cstarMatrix_nonneg' k M hM := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coe_comp, coe_toLinearMap,
        ← CStarMatrix.map_map]
      exact CompletelyPositiveMapClass.map_cstarMatrix_nonneg _ _ 
        (CompletelyPositiveMapClass.map_cstarMatrix_nonneg _ _ hM) }

lemma comp_assoc (f : A₃ →CP A₄) (g : A₂ →CP A₃) (h : A₁ →CP A₂) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

@[simp]
lemma id_comp (f : A₁ →CP A₂) : (CompletelyPositiveMap.id _).comp f = f := rfl

@[simp]
lemma comp_id (f : A₁ →CP A₂) : f.comp (CompletelyPositiveMap.id _) = f := rfl

instance : Zero (A₁ →CP A₂) where
  zero := .mk 0 fun k M hM => by
      change 0 ≤ M.map 0
      simp

instance : IsZeroApply (A₁ →CP A₂) where

instance : Add (A₁ →CP A₂) where
  add f g := .mk (f.toLinearMap + g.toLinearMap) fun k M hM => by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coe_add, coe_toLinearMap,
        CStarMatrix.map_add]
      exact add_nonneg (CompletelyPositiveMapClass.map_cstarMatrix_nonneg _ _ hM) 
        (CompletelyPositiveMapClass.map_cstarMatrix_nonneg _ _ hM)

instance : IsAddApply (A₁ →CP A₂) where
  add_apply _ _ _ := rfl

instance : SMul ℕ (A₁ →CP A₂) where
  smul n f := .mk (n • f.toLinearMap) fun k M h => by
    induction n with
    | zero =>
      simp only [zero_nsmul, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
      change 0 ≤ M.map 0
      simp
    | succ n ih =>
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coe_smul, coe_toLinearMap,
        CStarMatrix.map_smul, add_smul, one_smul, LinearMap.coe_add, CStarMatrix.map_add] at ih ⊢
      exact add_nonneg 
        (smul_nonneg (Nat.zero_le n) (CompletelyPositiveMapClass.map_cstarMatrix_nonneg f M h))
        (CompletelyPositiveMapClass.map_cstarMatrix_nonneg f M h)

instance : IsSMulApply ℕ (A₁ →CP A₂) where

@[simp]
lemma add_toLinearMap (f g : A₁ →CP A₂) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp]
lemma toLinearMap_nsmul (f : A₁ →CP A₂) (n : ℕ) :
    (n • f).toLinearMap = n • f.toLinearMap := rfl

instance : AddCommMonoid (A₁ →CP A₂) :=
  DFunLike.coe_injective.addCommMonoid _ rfl (by simp) (fun _ _ => by ext; simp)

end CompletelyPositiveMap

namespace NonUnitalStarAlgHomClass

variable {F A₁ A₂ : Type*} [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra A₂] [PartialOrder A₁]
  [PartialOrder A₂] [StarOrderedRing A₁] [StarOrderedRing A₂] [FunLike F A₁ A₂]
  [NonUnitalAlgHomClass F ℂ A₁ A₂] [StarHomClass F A₁ A₂]

open CStarMatrix CFC in
/-- Non-unital star algebra homomorphisms are completely positive. -/
instance instCompletelyPositiveMapClass : CompletelyPositiveMapClass F A₁ A₂ where
  map_cstarMatrix_nonneg' φ k M hM := by
    change 0 ≤ mapₙₐ (.ofClass φ) M
    exact map_nonneg _ hM

end NonUnitalStarAlgHomClass
