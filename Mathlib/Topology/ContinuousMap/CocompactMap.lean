/-
Copyright (c) 2022 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Cocompact continuous maps

The type of _cocompact continuous maps_ are those which tend to the cocompact filter on the
codomain along the cocompact filter on the domain. When the domain and codomain are Hausdorff, this
is equivalent to many other conditions, including that preimages of compact sets are compact. -/

@[expose] public section

universe u v w

open Filter Set

/-! ## Cocompact continuous maps -/

/-- A _cocompact continuous map_ is a continuous function between topological spaces which
tends to the cocompact filter along the cocompact filter. Functions for which preimages of compact
sets are compact always satisfy this property, and the converse holds for cocompact continuous maps
when the codomain is Hausdorff (see `CocompactMap.tendsto_of_forall_preimage` and
`CocompactMap.isCompact_preimage`).

Cocompact maps thus generalise proper maps, with which they correspond when the codomain is
Hausdorff. -/
structure CocompactMap (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :
    Type max u v
    extends ContinuousMap X Y where
  /-- The cocompact filter on `X` tends to the cocompact filter on `Y` under the function -/
  cocompact_tendsto' : Tendsto toFun (cocompact X) (cocompact Y)

section

/--
`CocompactMapClass F α β` states that `F` is a type of cocompact continuous maps.

You should also extend this typeclass when you extend `CocompactMap`.
-/
class CocompactMapClass (F : Type*) (α β : outParam Type*) [TopologicalSpace α]
  [TopologicalSpace β] [FunLike F α β] : Prop extends ContinuousMapClass F α β where
  /-- The cocompact filter on `α` tends to the cocompact filter on `β` under the function -/
  cocompact_tendsto (f : F) : Tendsto f (cocompact α) (cocompact β)

export CocompactMapClass (cocompact_tendsto)

/-- Turn a bundled morphism with a `CocompactMapClass` instance into a `CocompactMap`. -/
protected def CocompactMap.ofClass {F X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [FunLike F X Y] [CocompactMapClass F X Y] (f : F) :
    CocompactMap X Y :=
  { ContinuousMap.ofClass f with
    cocompact_tendsto' := cocompact_tendsto f }

@[deprecated (since := "2026-11-25")] alias CocompactMapClass.toCocompactMap :=
  CocompactMap.ofClass

end

namespace CocompactMap

section Basics

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

@[macro_inline]
instance : FunLike (CocompactMap X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr

instance : CocompactMapClass (CocompactMap X Y) X Y where
  map_continuous f := f.continuous_toFun
  cocompact_tendsto f := f.cocompact_tendsto'

@[simp]
protected theorem coe_ofClass {F : Type*} [FunLike F X Y] [CocompactMapClass F X Y] (f : F) :
    ⇑(CocompactMap.ofClass f) = f := rfl

@[simp]
theorem coe_toContinuousMap {f : CocompactMap X Y} : (f.toContinuousMap : X → Y) = f :=
  rfl

@[ext]
theorem ext {f g : CocompactMap X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Copy of a `CocompactMap` with a new `toFun` equal to the old one. Useful
to fix definitional equalities. -/
protected def copy (f : CocompactMap X Y) (f' : X → Y) (h : f' = f) : CocompactMap X Y where
  toFun := f'
  continuous_toFun := by
    rw [h]
    exact f.continuous_toFun
  cocompact_tendsto' := by
    simp_rw [h]
    exact f.cocompact_tendsto'

@[simp]
theorem coe_copy (f : CocompactMap X Y) (f' : X → Y) (h : f' = f) : ⇑(f.copy f' h) = f' :=
  rfl

theorem copy_eq (f : CocompactMap X Y) (f' : X → Y) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

@[simp]
theorem coe_mk (f : C(X, Y)) (h : Tendsto f (cocompact X) (cocompact Y)) :
    ⇑(⟨f, h⟩ : CocompactMap X Y) = f :=
  rfl

section

variable (X)

/-- The identity as a cocompact continuous map. -/
protected def id : CocompactMap X X :=
  ⟨ContinuousMap.id _, tendsto_id⟩

@[simp, norm_cast]
theorem coe_id : ⇑(CocompactMap.id X) = id :=
  rfl

end

instance : Inhabited (CocompactMap X X) :=
  ⟨CocompactMap.id X⟩

/-- The composition of cocompact continuous maps, as a cocompact continuous map. -/
def comp (f : CocompactMap Y Z) (g : CocompactMap X Y) : CocompactMap X Z :=
  ⟨f.toContinuousMap.comp g.toContinuousMap, (cocompact_tendsto f).comp (cocompact_tendsto g)⟩

@[simp]
theorem coe_comp (f : CocompactMap Y Z) (g : CocompactMap X Y) : ⇑(comp f g) = f ∘ g :=
  rfl

@[simp]
theorem comp_apply (f : CocompactMap Y Z) (g : CocompactMap X Y) (a : X) : comp f g a = f (g a) :=
  rfl

@[simp]
theorem comp_assoc (f : CocompactMap Z W) (g : CocompactMap Y Z) (h : CocompactMap X Y) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  rfl

@[simp]
theorem id_comp (f : CocompactMap X Y) : (CocompactMap.id _).comp f = f :=
  ext fun _ => rfl

@[simp]
theorem comp_id (f : CocompactMap X Y) : f.comp (CocompactMap.id _) = f :=
  ext fun _ => rfl

theorem tendsto_of_forall_preimage {f : X → Y} (h : ∀ s, IsCompact s → IsCompact (f ⁻¹' s)) :
    Tendsto f (cocompact X) (cocompact Y) := fun s hs =>
  match mem_cocompact.mp hs with
  | ⟨t, ht, hts⟩ =>
    mem_map.mpr (mem_cocompact.mpr ⟨f ⁻¹' t, h t ht, by simpa using preimage_mono hts⟩)

/-- Preimages of compact closed sets are compact under a cocompact continuous map. -/
theorem isCompact_preimage_of_isClosed (f : CocompactMap X Y)
    ⦃s : Set Y⦄ (hs : IsCompact s) (h's : IsClosed s) :
    IsCompact (f ⁻¹' s) := by
  obtain ⟨t, ht, hts⟩ :=
    mem_cocompact'.mp
      (by
        simpa only [preimage_image_preimage, preimage_compl] using
          mem_map.mp
            (cocompact_tendsto f <|
              mem_cocompact.mpr ⟨s, hs, compl_subset_compl.mpr (image_preimage_subset f _)⟩))
  exact
    ht.of_isClosed_subset (h's.preimage <| map_continuous f) (by simpa using hts)

/-- If the codomain is Hausdorff, preimages of compact sets are compact under a cocompact
continuous map. -/
theorem isCompact_preimage [T2Space Y] (f : CocompactMap X Y) ⦃s : Set Y⦄ (hs : IsCompact s) :
    IsCompact (f ⁻¹' s) :=
  isCompact_preimage_of_isClosed f hs hs.isClosed

end Basics

end CocompactMap

/-- A homeomorphism is a cocompact map. -/
@[simps]
def Homeomorph.toCocompactMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) : CocompactMap X Y where
  toFun := f
  continuous_toFun := f.continuous
  cocompact_tendsto' := by
    refine CocompactMap.tendsto_of_forall_preimage fun K hK => ?_
    have := f.toEquiv.image_symm_eq_preimage K
    simp only [coe_toEquiv] at this
    rw [← this]
    exact hK.image f.symm.continuous
