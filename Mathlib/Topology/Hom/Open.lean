/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Continuous open maps

This file defines bundled continuous open maps.

We use the `DFunLike` design, so each type of morphisms has a companion typeclass which is meant to
be satisfied by itself and all stricter types.

## Types of morphisms

* `ContinuousOpenMap`: Continuous open maps.

## Typeclasses

* `ContinuousOpenMapClass`
-/

@[expose] public section

open Function

variable {F X Y Z W : Type*}

/-- The type of continuous open maps from `X` to `Y`, aka Priestley homomorphisms. -/
structure ContinuousOpenMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] extends
  ContinuousMap X Y where
  map_open' : IsOpenMap toFun

@[inherit_doc] infixr:25 " →CO " => ContinuousOpenMap

section

/--
`ContinuousOpenMapClass F α β` states that `F` is a type of continuous open maps.

You should extend this class when you extend `ContinuousOpenMap`.
-/
class ContinuousOpenMapClass (F : Type*) (α β : outParam Type*) [TopologicalSpace α]
  [TopologicalSpace β] [FunLike F α β] : Prop extends ContinuousMapClass F α β where
  map_open (f : F) : IsOpenMap f

export ContinuousOpenMapClass (map_open)

/-- Turn a bundled morphism with a `ContinuousOpenMapClass` instance
into a `ContinuousOpenMap`. -/
protected def ContinuousOpenMap.ofClass [TopologicalSpace X] [TopologicalSpace Y] [FunLike F X Y]
    [ContinuousOpenMapClass F X Y] (f : F) : X →CO Y :=
  { ContinuousMap.ofClass f with
    map_open' := map_open f }

end

/-! ### Continuous open maps -/

namespace ContinuousOpenMap

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

@[macro_inline]
instance instFunLike : FunLike (X →CO Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr

instance : ContinuousOpenMapClass (X →CO Y) X Y where
  map_continuous f := f.continuous_toFun
  map_open f := f.map_open'

@[simp]
protected theorem coe_ofClass [FunLike F X Y] [ContinuousOpenMapClass F X Y] (f : F) :
    ⇑(ContinuousOpenMap.ofClass f) = f := rfl

theorem toFun_eq_coe {f : X →CO Y} : f.toFun = (f : X → Y) :=
  rfl

/-- `simp`-normal form of `toFun_eq_coe`. -/
@[simp]
theorem coe_toContinuousMap (f : X →CO Y) : (f.toContinuousMap : X → Y) = f := rfl

@[ext]
theorem ext {f g : X →CO Y} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Copy of a `ContinuousOpenMap` with a new `ContinuousMap` equal to the old one. Useful to fix
definitional equalities. -/
protected def copy (f : X →CO Y) (f' : X → Y) (h : f' = f) : X →CO Y :=
  ⟨f.toContinuousMap.copy f' h, h.symm.subst f.map_open'⟩

@[simp]
theorem coe_copy (f : X →CO Y) (f' : X → Y) (h : f' = f) : ⇑(f.copy f' h) = f' :=
  rfl

theorem copy_eq (f : X →CO Y) (f' : X → Y) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

variable (X)

/-- `id` as a `ContinuousOpenMap`. -/
protected def id : X →CO X :=
  ⟨ContinuousMap.id _, IsOpenMap.id⟩

instance : Inhabited (X →CO X) :=
  ⟨ContinuousOpenMap.id _⟩

@[simp, norm_cast]
theorem coe_id : ⇑(ContinuousOpenMap.id X) = id :=
  rfl

variable {X}

@[simp]
theorem id_apply (a : X) : ContinuousOpenMap.id X a = a :=
  rfl

/-- Composition of `ContinuousOpenMap`s as a `ContinuousOpenMap`. -/
def comp (f : Y →CO Z) (g : X →CO Y) : ContinuousOpenMap X Z :=
  ⟨f.toContinuousMap.comp g.toContinuousMap, f.map_open'.comp g.map_open'⟩

@[simp]
theorem coe_comp (f : Y →CO Z) (g : X →CO Y) : (f.comp g : X → Z) = f ∘ g :=
  rfl

@[simp]
theorem comp_apply (f : Y →CO Z) (g : X →CO Y) (a : X) : (f.comp g) a = f (g a) :=
  rfl

@[simp]
theorem comp_assoc (f : Z →CO W) (g : Y →CO Z) (h : X →CO Y) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  rfl

@[simp]
theorem comp_id (f : X →CO Y) : f.comp (ContinuousOpenMap.id X) = f :=
  ext fun _ => rfl

@[simp]
theorem id_comp (f : X →CO Y) : (ContinuousOpenMap.id Y).comp f = f :=
  ext fun _ => rfl

@[simp]
theorem cancel_right {g₁ g₂ : Y →CO Z} {f : X →CO Y} (hf : Surjective f) :
    g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h => ext <| hf.forall.2 <| DFunLike.ext_iff.1 h, fun h => congr_arg₂ _ h rfl⟩

@[simp]
theorem cancel_left {g : Y →CO Z} {f₁ f₂ : X →CO Y} (hg : Injective g) :
    g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h => ext fun a => hg <| by rw [← comp_apply, h, comp_apply], congr_arg _⟩

end ContinuousOpenMap
