/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Topology.Continuous
public import Mathlib.Topology.ContinuousMap.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Continuous order homomorphisms

This file defines continuous order homomorphisms, that is maps which are both continuous and
monotone. They are also called Priestley homomorphisms because they are the morphisms of the
category of Priestley spaces.

We use the `DFunLike` design, so each type of morphisms has a companion typeclass which is meant to
be satisfied by itself and all stricter types.

## Types of morphisms

* `ContinuousOrderHom`: Continuous monotone functions, aka Priestley homomorphisms.

## Typeclasses

* `ContinuousOrderHomClass`
-/

@[expose] public section

open Function

variable {F X Y Z W : Type*}

/-- The type of continuous monotone maps from `α` to `β`, aka Priestley homomorphisms. -/
structure ContinuousOrderHom (α β : Type*) [Preorder α] [Preorder β] [TopologicalSpace α]
  [TopologicalSpace β] extends OrderHom α β where
  continuous_toFun : Continuous toFun

@[inherit_doc] infixr:25 " →Co " => ContinuousOrderHom

section

/--
`ContinuousOrderHomClass F α β` states that `F` is a type of continuous monotone maps.

You should extend this class when you extend `ContinuousOrderHom`.
-/
class ContinuousOrderHomClass (F : Type*) (α β : outParam Type*) [Preorder α] [Preorder β]
    [TopologicalSpace α] [TopologicalSpace β] [FunLike F α β] : Prop
    extends ContinuousMapClass F α β where
  map_monotone (f : F) : Monotone f

namespace ContinuousOrderHomClass

variable [Preorder X] [Preorder Y] [TopologicalSpace X] [TopologicalSpace Y]
  [FunLike F X Y] [ContinuousOrderHomClass F X Y]

-- See note [lower instance priority]
instance (priority := 100) toOrderHomClass :
    OrderHomClass F X Y :=
  { ‹ContinuousOrderHomClass F X Y› with
    map_rel := ContinuousOrderHomClass.map_monotone }

/-- Turn an element of a type `F` satisfying `ContinuousOrderHomClass F X Y` into an actual
`ContinuousOrderHom`. -/
protected def _root_.ContinuousOrderHom.ofClass (f : F) : X →Co Y :=
    { toFun := f
      monotone' := ContinuousOrderHomClass.map_monotone f
      continuous_toFun := map_continuous f }

@[deprecated (since := "2026-12-01")] alias toContinuousOrderHom :=
  ContinuousOrderHom.ofClass

end ContinuousOrderHomClass
/-! ### Top homomorphisms -/

namespace ContinuousOrderHom

variable [TopologicalSpace X] [Preorder X] [TopologicalSpace Y]

section Preorder

variable [Preorder Y] [TopologicalSpace Z] [Preorder Z] [TopologicalSpace W] [Preorder W]

/-- Reinterpret a `ContinuousOrderHom` as a `ContinuousMap`. -/
def toContinuousMap (f : X →Co Y) : C(X, Y) :=
  { f with }

@[macro_inline]
instance instFunLike : FunLike (X →Co Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr

instance : ContinuousOrderHomClass (X →Co Y) X Y where
  map_monotone f := f.monotone'
  map_continuous f := f.continuous_toFun

@[simp]
protected theorem coe_ofClass [FunLike F X Y] [ContinuousOrderHomClass F X Y] (f : F) :
    ⇑(ContinuousOrderHom.ofClass f) = f := rfl

@[simp] theorem coe_toOrderHom (f : X →Co Y) : ⇑f.toOrderHom = f := rfl

theorem toFun_eq_coe {f : X →Co Y} : f.toFun = (f : X → Y) := rfl

@[ext]
theorem ext {f g : X →Co Y} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Copy of a `ContinuousOrderHom` with a new `ContinuousMap` equal to the old one. Useful to fix
definitional equalities. -/
protected def copy (f : X →Co Y) (f' : X → Y) (h : f' = f) : X →Co Y :=
  ⟨f.toOrderHom.copy f' h, h.symm.subst f.continuous_toFun⟩

@[simp]
theorem coe_copy (f : X →Co Y) (f' : X → Y) (h : f' = f) : ⇑(f.copy f' h) = f' :=
  rfl

theorem copy_eq (f : X →Co Y) (f' : X → Y) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

variable (X)

/-- `id` as a `ContinuousOrderHom`. -/
protected def id : X →Co X :=
  ⟨OrderHom.id, continuous_id⟩

instance : Inhabited (X →Co X) :=
  ⟨ContinuousOrderHom.id _⟩

@[simp, norm_cast]
theorem coe_id : ⇑(ContinuousOrderHom.id X) = id :=
  rfl

variable {X}

@[simp]
theorem id_apply (a : X) : ContinuousOrderHom.id X a = a :=
  rfl

/-- Composition of `ContinuousOrderHom`s as a `ContinuousOrderHom`. -/
def comp (f : Y →Co Z) (g : X →Co Y) : ContinuousOrderHom X Z :=
  ⟨f.toOrderHom.comp g.toOrderHom, f.continuous_toFun.comp g.continuous_toFun⟩

@[simp]
theorem coe_comp (f : Y →Co Z) (g : X →Co Y) : (f.comp g : X → Z) = f ∘ g :=
  rfl

@[simp]
theorem comp_apply (f : Y →Co Z) (g : X →Co Y) (a : X) : (f.comp g) a = f (g a) :=
  rfl

@[simp]
theorem comp_assoc (f : Z →Co W) (g : Y →Co Z) (h : X →Co Y) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  rfl

@[simp]
theorem comp_id (f : X →Co Y) : f.comp (ContinuousOrderHom.id X) = f :=
  ext fun _ => rfl

@[simp]
theorem id_comp (f : X →Co Y) : (ContinuousOrderHom.id Y).comp f = f :=
  ext fun _ => rfl

@[simp]
theorem cancel_right {g₁ g₂ : Y →Co Z} {f : X →Co Y} (hf : Surjective f) :
    g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h => ext <| hf.forall.2 <| DFunLike.ext_iff.1 h, fun h => congr_arg₂ _ h rfl⟩

@[simp]
theorem cancel_left {g : Y →Co Z} {f₁ f₂ : X →Co Y} (hg : Injective g) :
    g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h => ext fun a => hg <| by rw [← comp_apply, h, comp_apply], congr_arg _⟩

instance : Preorder (X →Co Y) :=
  Preorder.lift ((↑) : (X →Co Y) → X → Y)

end Preorder

instance [PartialOrder Y] : PartialOrder (X →Co Y) :=
  PartialOrder.lift ((↑) : (X →Co Y) → X → Y) DFunLike.coe_injective

end ContinuousOrderHom

end
