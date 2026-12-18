/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Order.Hom.Bounded
public import Mathlib.Topology.Order.Hom.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Esakia morphisms

This file defines pseudo-epimorphisms and Esakia morphisms.

We use the `DFunLike` design, so each type of morphisms has a companion typeclass which is meant to
be satisfied by itself and all stricter types.

## Types of morphisms

* `PseudoEpimorphism`: Pseudo-epimorphisms. Maps `f` such that `f a ≤ b` implies the existence of
  `a'` such that `a ≤ a'` and `f a' = b`.
* `EsakiaHom`: Esakia morphisms. Continuous pseudo-epimorphisms.

## Typeclasses

* `PseudoEpimorphismClass`
* `EsakiaHomClass`

## References

* [Wikipedia, _Esakia space_](https://en.wikipedia.org/wiki/Esakia_space)
-/

@[expose] public section

open Function

variable {F X Y Z W : Type*}

/-- The type of pseudo-epimorphisms, aka p-morphisms, aka bounded maps, from `α` to `β`. -/
structure PseudoEpimorphism (α β : Type*) [Preorder α] [Preorder β] extends α →o β where
  exists_map_eq_of_map_le' ⦃a : α⦄ ⦃b : β⦄ : toFun a ≤ b → ∃ c, a ≤ c ∧ toFun c = b

attribute [coe] PseudoEpimorphism.toOrderHom

/-- The type of Esakia morphisms, aka continuous pseudo-epimorphisms, from `X` to `Y`. -/
structure EsakiaHom (X Y : Type*) [TopologicalSpace X] [Preorder X] [TopologicalSpace Y]
  [Preorder Y] extends X →Co Y where
  exists_map_eq_of_map_le' ⦃a : X⦄ ⦃b : Y⦄ : toFun a ≤ b → ∃ c, a ≤ c ∧ toFun c = b

attribute [coe] EsakiaHom.toContinuousOrderHom

section

/--
`PseudoEpimorphismClass F α β` states that `F` is a type of `⊔`-preserving morphisms.

You should extend this class when you extend `PseudoEpimorphism`.
-/
class PseudoEpimorphismClass (F : Type*) (α β : outParam Type*)
    [Preorder α] [Preorder β] [FunLike F α β] : Prop
    extends OrderHomClass F α β where
  exists_map_eq_of_map_le (f : F) ⦃a : α⦄ ⦃b : β⦄ : f a ≤ b → ∃ c, a ≤ c ∧ f c = b

/--
`EsakiaHomClass F α β` states that `F` is a type of lattice morphisms.

You should extend this class when you extend `EsakiaHom`.
-/
class EsakiaHomClass (F : Type*) (α β : outParam Type*) [TopologicalSpace α] [Preorder α]
    [TopologicalSpace β] [Preorder β] [FunLike F α β] : Prop
    extends ContinuousOrderHomClass F α β where
  exists_map_eq_of_map_le (f : F) ⦃a : α⦄ ⦃b : β⦄ : f a ≤ b → ∃ c, a ≤ c ∧ f c = b

end

export PseudoEpimorphismClass (exists_map_eq_of_map_le)

section Hom

variable [FunLike F X Y]

-- See note [lower instance priority]
instance (priority := 100) PseudoEpimorphismClass.toTopHomClass [PartialOrder X] [OrderTop X]
    [Preorder Y] [OrderTop Y] [PseudoEpimorphismClass F X Y] : TopHomClass F X Y where
  map_top f := by
    let ⟨b, h⟩ := exists_map_eq_of_map_le f (@le_top _ _ _ <| f ⊤)
    rw [← top_le_iff.1 h.1, h.2]

-- See note [lower instance priority]
instance (priority := 100) EsakiaHomClass.toPseudoEpimorphismClass [TopologicalSpace X] [Preorder X]
    [TopologicalSpace Y] [Preorder Y] [EsakiaHomClass F X Y] : PseudoEpimorphismClass F X Y :=
  { ‹EsakiaHomClass F X Y› with
    map_rel := ContinuousOrderHomClass.map_monotone }

/-- Turn a bundled morphism with a `PseudoEpimorphismClass` instance into a `PseudoEpimorphism`. -/
protected def PseudoEpimorphism.ofClass [Preorder X] [Preorder Y] [PseudoEpimorphismClass F X Y]
    (f : F) : PseudoEpimorphism X Y :=
  { OrderHom.ofClass f with exists_map_eq_of_map_le' := exists_map_eq_of_map_le f }

/-- Turn a bundled morphism with an `EsakiaHomClass` instance into an `EsakiaHomClass`. -/
protected def EsakiaHom.ofClass [TopologicalSpace X] [Preorder X] [TopologicalSpace Y] [Preorder Y]
    [EsakiaHomClass F X Y] (f : F) : EsakiaHom X Y :=
  { ContinuousOrderHom.ofClass f with exists_map_eq_of_map_le' := exists_map_eq_of_map_le f }

end Hom

-- See note [lower instance priority]
instance (priority := 100) OrderIsoClass.toPseudoEpimorphismClass [Preorder X] [Preorder Y]
    [EquivLike F X Y] [OrderIsoClass F X Y] : PseudoEpimorphismClass F X Y where
  exists_map_eq_of_map_le f _a b h :=
    ⟨EquivLike.inv f b, (le_map_inv_iff f).2 h, EquivLike.right_inv _ _⟩

/-! ### Pseudo-epimorphisms -/

namespace PseudoEpimorphism

variable [Preorder X] [Preorder Y] [Preorder Z] [Preorder W]

@[macro_inline]
instance instFunLike : FunLike (PseudoEpimorphism X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr

instance : PseudoEpimorphismClass (PseudoEpimorphism X Y) X Y where
  map_rel f _ _ h := f.monotone' h
  exists_map_eq_of_map_le := PseudoEpimorphism.exists_map_eq_of_map_le'

@[simp]
protected theorem coe_ofClass [FunLike F X Y] [PseudoEpimorphismClass F X Y] (f : F) :
    ⇑(PseudoEpimorphism.ofClass f) = f := rfl

@[simp]
theorem toOrderHom_eq_coe (f : PseudoEpimorphism X Y) : ⇑f.toOrderHom = f := rfl

theorem toFun_eq_coe {f : PseudoEpimorphism X Y} : f.toFun = (f : X → Y) := rfl

@[ext]
theorem ext {f g : PseudoEpimorphism X Y} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Copy of a `PseudoEpimorphism` with a new `toFun` equal to the old one. Useful to fix
definitional equalities. -/
protected def copy (f : PseudoEpimorphism X Y) (f' : X → Y) (h : f' = f) : PseudoEpimorphism X Y :=
  ⟨f.toOrderHom.copy f' h, by simpa only [h.symm, toFun_eq_coe] using! f.exists_map_eq_of_map_le'⟩

@[simp]
theorem coe_copy (f : PseudoEpimorphism X Y) (f' : X → Y) (h : f' = f) : ⇑(f.copy f' h) = f' := rfl

theorem copy_eq (f : PseudoEpimorphism X Y) (f' : X → Y) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

variable (X)

/-- `id` as a `PseudoEpimorphism`. -/
protected def id : PseudoEpimorphism X X :=
  ⟨OrderHom.id, fun _ b h => ⟨b, h, rfl⟩⟩

instance : Inhabited (PseudoEpimorphism X X) :=
  ⟨PseudoEpimorphism.id X⟩

@[simp, norm_cast]
theorem coe_id : ⇑(PseudoEpimorphism.id X) = id := rfl

@[simp, norm_cast]
theorem toOrderHom_id : (PseudoEpimorphism.id X).toOrderHom = OrderHom.id := rfl

@[deprecated toOrderHom_id +typeChanged (since := "2026-12-04")]
theorem coe_id_orderHom : OrderHom.ofClass (PseudoEpimorphism.id X) = OrderHom.id := rfl

variable {X}

@[simp]
theorem id_apply (a : X) : PseudoEpimorphism.id X a = a := rfl

/-- Composition of `PseudoEpimorphism`s as a `PseudoEpimorphism`. -/
def comp (g : PseudoEpimorphism Y Z) (f : PseudoEpimorphism X Y) : PseudoEpimorphism X Z :=
  ⟨g.toOrderHom.comp f.toOrderHom, fun a b h₀ => by
    obtain ⟨b, h₁, rfl⟩ := g.exists_map_eq_of_map_le' h₀
    obtain ⟨b, h₂, rfl⟩ := f.exists_map_eq_of_map_le' h₁
    exact ⟨b, h₂, rfl⟩⟩

@[simp]
theorem coe_comp (g : PseudoEpimorphism Y Z) (f : PseudoEpimorphism X Y) :
    (g.comp f : X → Z) = g ∘ f := rfl

@[simp]
theorem toOrderHom_comp (g : PseudoEpimorphism Y Z) (f : PseudoEpimorphism X Y) :
    (g.comp f).toOrderHom = g.toOrderHom.comp f.toOrderHom := rfl

@[deprecated toOrderHom_comp +typeChanged (since := "2026-12-04")]
theorem coe_comp_orderHom (g : PseudoEpimorphism Y Z) (f : PseudoEpimorphism X Y) :
    OrderHom.ofClass (g.comp f) = (OrderHom.ofClass g).comp (.ofClass f) := rfl

@[simp]
theorem comp_apply (g : PseudoEpimorphism Y Z) (f : PseudoEpimorphism X Y) (a : X) :
    (g.comp f) a = g (f a) := rfl

@[simp]
theorem comp_assoc (h : PseudoEpimorphism Z W) (g : PseudoEpimorphism Y Z)
    (f : PseudoEpimorphism X Y) : (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp]
theorem comp_id (f : PseudoEpimorphism X Y) : f.comp (PseudoEpimorphism.id X) = f :=
  ext fun _ => rfl

@[simp]
theorem id_comp (f : PseudoEpimorphism X Y) : (PseudoEpimorphism.id Y).comp f = f :=
  ext fun _ => rfl

@[simp]
theorem cancel_right {g₁ g₂ : PseudoEpimorphism Y Z} {f : PseudoEpimorphism X Y}
    (hf : Surjective f) : g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h => ext <| hf.forall.2 <| DFunLike.ext_iff.1 h, congr_arg (comp · f)⟩

@[simp]
theorem cancel_left {g : PseudoEpimorphism Y Z} {f₁ f₂ : PseudoEpimorphism X Y} (hg : Injective g) :
    g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h => ext fun a => hg <| by rw [← comp_apply, h, comp_apply], congr_arg _⟩

end PseudoEpimorphism

/-! ### Esakia morphisms -/

namespace EsakiaHom

variable [TopologicalSpace X] [Preorder X] [TopologicalSpace Y] [Preorder Y] [TopologicalSpace Z]
  [Preorder Z] [TopologicalSpace W] [Preorder W]

@[coe]
def toPseudoEpimorphism (f : EsakiaHom X Y) : PseudoEpimorphism X Y :=
  { f with }

@[macro_inline]
instance instFunLike : FunLike (EsakiaHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := g
    congr

instance : EsakiaHomClass (EsakiaHom X Y) X Y where
  map_monotone f := f.monotone'
  map_continuous f := f.continuous_toFun
  exists_map_eq_of_map_le f := f.exists_map_eq_of_map_le'

@[simp]
protected theorem coe_ofClass [FunLike F X Y] [EsakiaHomClass F X Y] (f : F) :
    ⇑(EsakiaHom.ofClass f) = f := rfl

@[simp]
theorem toContinuousOrderHom_coe {f : EsakiaHom X Y} :
    f.toContinuousOrderHom = (f : X → Y) := rfl

theorem toFun_eq_coe {f : EsakiaHom X Y} : f.toFun = (f : X → Y) := rfl

@[ext]
theorem ext {f g : EsakiaHom X Y} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Copy of an `EsakiaHom` with a new `toFun` equal to the old one. Useful to fix definitional
equalities. -/
protected def copy (f : EsakiaHom X Y) (f' : X → Y) (h : f' = f) : EsakiaHom X Y :=
  ⟨f.toContinuousOrderHom.copy f' h, by
    simpa only [h.symm, toFun_eq_coe] using! f.exists_map_eq_of_map_le'⟩

@[simp]
theorem coe_copy (f : EsakiaHom X Y) (f' : X → Y) (h : f' = f) : ⇑(f.copy f' h) = f' := rfl

theorem copy_eq (f : EsakiaHom X Y) (f' : X → Y) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

variable (X)

/-- `id` as an `EsakiaHom`. -/
protected def id : EsakiaHom X X :=
  ⟨ContinuousOrderHom.id X, fun _ b h => ⟨b, h, rfl⟩⟩

instance : Inhabited (EsakiaHom X X) :=
  ⟨EsakiaHom.id X⟩

@[simp, norm_cast]
theorem coe_id : ⇑(EsakiaHom.id X) = id := rfl

@[simp, norm_cast]
theorem toPseudoEpimorphism_id :
    (EsakiaHom.id X).toPseudoEpimorphism = PseudoEpimorphism.id X := rfl

@[deprecated toPseudoEpimorphism_id +typeChanged (since := "2026-12-01")]
theorem coe_id_pseudoEpimorphism :
    PseudoEpimorphism.ofClass (EsakiaHom.id X) = PseudoEpimorphism.id X := rfl

variable {X}

@[simp]
theorem id_apply (a : X) : EsakiaHom.id X a = a := rfl

@[simp, norm_cast]
theorem toContinuousOrderHom_id :
    (EsakiaHom.id X).toContinuousOrderHom = ContinuousOrderHom.id X := rfl

@[deprecated toContinuousOrderHom_id +typeChanged (since := "2026-12-01")]
theorem coe_id_continuousOrderHom :
    ContinuousOrderHom.ofClass (EsakiaHom.id X) = ContinuousOrderHom.id X := rfl

/-- Composition of `EsakiaHom`s as an `EsakiaHom`. -/
def comp (g : EsakiaHom Y Z) (f : EsakiaHom X Y) : EsakiaHom X Z :=
  ⟨g.toContinuousOrderHom.comp f.toContinuousOrderHom, fun a b h₀ => by
    obtain ⟨b, h₁, rfl⟩ := g.exists_map_eq_of_map_le' h₀
    obtain ⟨b, h₂, rfl⟩ := f.exists_map_eq_of_map_le' h₁
    exact ⟨b, h₂, rfl⟩⟩

@[simp]
theorem toContinuousOrderHom_comp (g : EsakiaHom Y Z) (f : EsakiaHom X Y) :
    (g.comp f).toContinuousOrderHom = g.toContinuousOrderHom.comp f.toContinuousOrderHom := rfl

@[deprecated toContinuousOrderHom_comp +typeChanged (since := "2026-12-01")]
theorem coe_comp_continuousOrderHom (g : EsakiaHom Y Z) (f : EsakiaHom X Y) :
    ContinuousOrderHom.ofClass (g.comp f) = (ContinuousOrderHom.ofClass g).comp (.ofClass f) := rfl

@[simp]
theorem toPseudoEpimorphism_comp (g : EsakiaHom Y Z) (f : EsakiaHom X Y) :
    (g.comp f).toPseudoEpimorphism = g.toPseudoEpimorphism.comp f.toPseudoEpimorphism := rfl

@[deprecated toPseudoEpimorphism_comp +typeChanged (since := "2026-12-01")]
theorem coe_comp_pseudoEpimorphism (g : EsakiaHom Y Z) (f : EsakiaHom X Y) :
    PseudoEpimorphism.ofClass (g.comp f) = (PseudoEpimorphism.ofClass g).comp (.ofClass f) := rfl

@[simp]
theorem coe_comp (g : EsakiaHom Y Z) (f : EsakiaHom X Y) : (g.comp f : X → Z) = g ∘ f := rfl

@[simp]
theorem comp_apply (g : EsakiaHom Y Z) (f : EsakiaHom X Y) (a : X) : (g.comp f) a = g (f a) := rfl

@[simp]
theorem comp_assoc (h : EsakiaHom Z W) (g : EsakiaHom Y Z) (f : EsakiaHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp]
theorem comp_id (f : EsakiaHom X Y) : f.comp (EsakiaHom.id X) = f :=
  ext fun _ => rfl

@[simp]
theorem id_comp (f : EsakiaHom X Y) : (EsakiaHom.id Y).comp f = f :=
  ext fun _ => rfl

@[simp]
theorem cancel_right {g₁ g₂ : EsakiaHom Y Z} {f : EsakiaHom X Y} (hf : Surjective f) :
    g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h => ext <| hf.forall.2 <| DFunLike.ext_iff.1 h, congr_arg (comp · f)⟩

@[simp]
theorem cancel_left {g : EsakiaHom Y Z} {f₁ f₂ : EsakiaHom X Y} (hg : Injective g) :
    g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h => ext fun a => hg <| by rw [← comp_apply, h, comp_apply], congr_arg _⟩

end EsakiaHom
