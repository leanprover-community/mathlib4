/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Maps.Proper.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Spectral maps

This file defines spectral maps. A map is spectral when it's continuous and the preimage of a
compact open set is compact open.

## Main declarations

* `IsSpectralMap`: Predicate for a map to be spectral.
* `SpectralMap`: Bundled spectral maps.
* `SpectralMapClass`: Typeclass for a type to be a type of spectral maps.

## TODO

Once we have `SpectralSpace`, `IsSpectralMap` should move to `Mathlib/Topology/Spectral/Basic.lean`.
-/

@[expose] public section

open Function

variable {F X Y Z W : Type*}

section Unbundled

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {s : Set Y}

/-- A function between topological spaces is spectral if it is continuous and the preimage of every
compact open set is compact open. -/
@[stacks 005A, stacks 08YG]
structure IsSpectralMap (f : X → Y) : Prop extends Continuous f where
  /-- A function between topological spaces is spectral if it is continuous and the preimage of
  every compact open set is compact open. -/
  isCompact_preimage_of_isOpen ⦃s : Set Y⦄ : IsOpen s → IsCompact s → IsCompact (f ⁻¹' s)

theorem IsCompact.preimage_of_isOpen (hf : IsSpectralMap f) (h₀ : IsCompact s) (h₁ : IsOpen s) :
    IsCompact (f ⁻¹' s) :=
  hf.isCompact_preimage_of_isOpen h₁ h₀

theorem IsSpectralMap.continuous {f : X → Y} (hf : IsSpectralMap f) : Continuous f :=
  hf.toContinuous

theorem isSpectralMap_id : IsSpectralMap (@id X) :=
  ⟨continuous_id, fun _s _ => id⟩

@[stacks 005B]
theorem IsSpectralMap.comp {f : Y → Z} {g : X → Y} (hf : IsSpectralMap f) (hg : IsSpectralMap g) :
    IsSpectralMap (f ∘ g) :=
  ⟨hf.continuous.comp hg.continuous, fun _s hs₀ hs₁ =>
    ((hs₁.preimage_of_isOpen hf hs₀).preimage_of_isOpen hg) (hs₀.preimage hf.continuous)⟩

theorem IsProperMap.isSpectralMap {f : X → Y} (hf : IsProperMap f) : IsSpectralMap f :=
  ⟨hf.toContinuous, fun _ _ ↦ hf.isCompact_preimage⟩

end Unbundled

/-- The type of spectral maps from `X` to `Y`. -/
structure SpectralMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- function between topological spaces -/
  toFun : X → Y
  /-- proof that `toFun` is a spectral map -/
  spectral' : IsSpectralMap toFun

section

/--
`SpectralMapClass F X Y` states that `F` is a type of spectral maps.

You should extend this class when you extend `SpectralMap`.
-/
class SpectralMapClass (F X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [FunLike F X Y] : Prop where
  /-- statement that `F` is a type of spectral maps -/
  map_spectral (f : F) : IsSpectralMap f

end

export SpectralMapClass (map_spectral)

attribute [simp] map_spectral

/-- Turn a bundled morphism with a `SpectralMapClass` instance into a `SpectralMap`. -/
protected def SpectralMap.ofClass [TopologicalSpace X] [TopologicalSpace Y] [FunLike F X Y]
    [SpectralMapClass F X Y] (f : F) : SpectralMap X Y where
  toFun := f
  spectral' := map_spectral f

-- See note [lower instance priority]
instance (priority := 100) SpectralMapClass.toContinuousMapClass [TopologicalSpace X]
    [TopologicalSpace Y] [FunLike F X Y] [SpectralMapClass F X Y] : ContinuousMapClass F X Y :=
  { ‹SpectralMapClass F X Y› with map_continuous := fun f => (map_spectral f).continuous }

/-! ### Spectral maps -/

namespace SpectralMap

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- Reinterpret a `SpectralMap` as a `ContinuousMap`. -/
def toContinuousMap (f : SpectralMap X Y) : ContinuousMap X Y :=
  ⟨_, f.spectral'.continuous⟩

@[macro_inline]
instance instFunLike : FunLike (SpectralMap X Y) X Y where
  coe := SpectralMap.toFun
  coe_injective f g h := by cases f; cases g; congr

instance : SpectralMapClass (SpectralMap X Y) X Y where
  map_spectral f := f.spectral'

@[simp]
theorem coe_toContinuousMap (f : SpectralMap X Y) : ⇑f.toContinuousMap = f := rfl

@[simp]
protected theorem coe_ofClass [FunLike F X Y] [SpectralMapClass F X Y] (f : F) :
    ⇑(SpectralMap.ofClass f) = f := rfl

@[simp]
theorem toFun_eq_coe {f : SpectralMap X Y} : f.toFun = (f : X → Y) :=
  rfl

@[ext]
theorem ext {f g : SpectralMap X Y} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Copy of a `SpectralMap` with a new `toFun` equal to the old one. Useful to fix definitional
equalities. -/
protected def copy (f : SpectralMap X Y) (f' : X → Y) (h : f' = f) : SpectralMap X Y :=
  ⟨f', h.symm.subst f.spectral'⟩

@[simp]
theorem coe_copy (f : SpectralMap X Y) (f' : X → Y) (h : f' = f) : ⇑(f.copy f' h) = f' :=
  rfl

theorem copy_eq (f : SpectralMap X Y) (f' : X → Y) (h : f' = f) : f.copy f' h = f :=
  DFunLike.ext' h

variable (X)

/-- `id` as a `SpectralMap`. -/
protected def id : SpectralMap X X :=
  ⟨id, isSpectralMap_id⟩

instance : Inhabited (SpectralMap X X) :=
  ⟨SpectralMap.id X⟩

@[simp, norm_cast]
theorem coe_id : ⇑(SpectralMap.id X) = id :=
  rfl

variable {X}

@[simp]
theorem id_apply (a : X) : SpectralMap.id X a = a :=
  rfl

/-- Composition of `SpectralMap`s as a `SpectralMap`. -/
def comp (f : SpectralMap Y Z) (g : SpectralMap X Y) : SpectralMap X Z :=
  ⟨f.toContinuousMap.comp g.toContinuousMap, f.spectral'.comp g.spectral'⟩

@[simp]
theorem coe_comp (f : SpectralMap Y Z) (g : SpectralMap X Y) : (f.comp g : X → Z) = f ∘ g :=
  rfl

@[simp]
theorem comp_apply (f : SpectralMap Y Z) (g : SpectralMap X Y) (a : X) : (f.comp g) a = f (g a) :=
  rfl

@[deprecated ContinuousMap.coe_ofClass +typeChanged (since := "2026-11-25")]
theorem coe_comp_continuousMap (f : SpectralMap Y Z) (g : SpectralMap X Y) :
    f ∘ g = (ContinuousMap.ofClass f) ∘ (ContinuousMap.ofClass g) :=by
  rfl

@[simp]
theorem toContinuousMap_comp (f : SpectralMap Y Z) (g : SpectralMap X Y) :
    (f.comp g).toContinuousMap = f.toContinuousMap.comp g.toContinuousMap :=
  rfl

@[deprecated (since := "2026-11-25")] alias coe_comp_continuousMap' := toContinuousMap_comp

@[simp]
theorem comp_assoc (f : SpectralMap Z W) (g : SpectralMap Y Z) (h : SpectralMap X Y) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  rfl

@[simp]
theorem comp_id (f : SpectralMap X Y) : f.comp (SpectralMap.id X) = f :=
  ext fun _a => rfl

@[simp]
theorem id_comp (f : SpectralMap X Y) : (SpectralMap.id Y).comp f = f :=
  ext fun _a => rfl

@[simp]
theorem cancel_right {g₁ g₂ : SpectralMap Y Z} {f : SpectralMap X Y} (hf : Surjective f) :
    g₁.comp f = g₂.comp f ↔ g₁ = g₂ :=
  ⟨fun h => ext <| hf.forall.2 <| DFunLike.ext_iff.1 h,
   fun a => of_eq congr(comp $a f)⟩

@[simp]
theorem cancel_left {g : SpectralMap Y Z} {f₁ f₂ : SpectralMap X Y} (hg : Injective g) :
    g.comp f₁ = g.comp f₂ ↔ f₁ = f₂ :=
  ⟨fun h => ext fun a => hg <| by rw [← comp_apply, h, comp_apply], congr_arg _⟩

end SpectralMap
