/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Topology.PartialHomeomorph.IsImage

/-!
# Partial homeomorphisms: composition

## Main definitions

* `PartialHomeomorph.trans`: the composition of two partial homeomorphisms, defined on the maximal
  set where the composition makes sense;
* `Homeomorph.transPartialHomeomorph`, `PartialHomeomorph.transHomeomorph`: composition of a partial
  homeomorphism with a homeomorphism, with better definitional equalities for `source` and `target`.
-/

@[expose] public section

open Function Set

variable {X Y Z Z' : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Z']

namespace PartialHomeomorph

variable (e : PartialHomeomorph X Y) (e' : PartialHomeomorph Y Z)

/-- Composition of two partial homeomorphisms, restricted to the maximal domain where it is well
defined. -/
@[trans]
protected def trans : PartialHomeomorph X Z where
  toPartialEquiv := e.toPartialEquiv.trans e'.toPartialEquiv
  continuousOn_toFun := e'.continuousOn.comp (e.continuousOn.mono inter_subset_left) fun _ hx ↦ hx.2
  continuousOn_invFun :=
    e.continuousOn_symm.comp (e'.continuousOn_symm.mono inter_subset_left) fun _ hx ↦ hx.2

@[simp]
theorem trans_toPartialEquiv :
    (e.trans e').toPartialEquiv = e.toPartialEquiv.trans e'.toPartialEquiv :=
  rfl

@[simp]
theorem coe_trans : (e.trans e' : X → Z) = e' ∘ e :=
  rfl

@[simp]
theorem coe_trans_symm : ((e.trans e').symm : Z → X) = e.symm ∘ e'.symm :=
  rfl

theorem trans_apply {x : X} : (e.trans e') x = e' (e x) :=
  rfl

theorem trans_symm_eq_symm_trans_symm : (e.trans e').symm = e'.symm.trans e.symm :=
  rfl

theorem trans_source : (e.trans e').source = e.source ∩ e ⁻¹' e'.source :=
  rfl

theorem trans_source' : (e.trans e').source = e.source ∩ e ⁻¹' (e.target ∩ e'.source) :=
  e.toPartialEquiv.trans_source' e'.toPartialEquiv

theorem trans_source'' : (e.trans e').source = e.symm '' (e.target ∩ e'.source) :=
  e.toPartialEquiv.trans_source'' e'.toPartialEquiv

theorem image_trans_source : e '' (e.trans e').source = e.target ∩ e'.source :=
  e.toPartialEquiv.image_trans_source e'.toPartialEquiv

theorem trans_target : (e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target :=
  rfl

theorem trans_target' : (e.trans e').target = e'.target ∩ e'.symm ⁻¹' (e'.source ∩ e.target) :=
  trans_source' e'.symm e.symm

theorem trans_target'' : (e.trans e').target = e' '' (e'.source ∩ e.target) :=
  trans_source'' e'.symm e.symm

theorem symm_image_trans_target : e'.symm '' (e.trans e').target = e'.source ∩ e.target :=
  image_trans_source e'.symm e.symm

variable {e e'} in
/-- If both partial homeomorphisms have open sources, then so does their composition.
The targets don't have to be open. -/
theorem isOpen_trans_source (he : IsOpen e.source) (he' : IsOpen e'.source) :
    IsOpen (e.trans e').source :=
  e.continuousOn.isOpen_inter_preimage he he'

theorem trans_assoc (e'' : PartialHomeomorph Z Z') :
    (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  toPartialEquiv_injective <| PartialEquiv.trans_assoc _ _ _

@[simp]
theorem trans_refl : e.trans (PartialHomeomorph.refl Y) = e :=
  toPartialEquiv_injective e.toPartialEquiv.trans_refl

@[simp]
theorem refl_trans : (PartialHomeomorph.refl X).trans e = e :=
  toPartialEquiv_injective e.toPartialEquiv.refl_trans

theorem ofSet_trans (s : Set X) : (ofSet s).trans e = e.restr s :=
  PartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) <| inter_comm _ _

@[simp]
theorem ofSet_trans_ofSet (s s' : Set X) : (ofSet s).trans (ofSet s') = ofSet (s ∩ s') :=
  PartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- Composition of partial homeomorphisms respects equivalence. -/
theorem EqOnSource.trans' {e e' : PartialHomeomorph X Y} {f f' : PartialHomeomorph Y Z}
    (he : e ≈ e') (hf : f ≈ f') : e.trans f ≈ e'.trans f' :=
  PartialEquiv.EqOnSource.trans' he hf

/-- Postcompose a partial homeomorphism with a homeomorphism.
We modify the source and target to have better definitional behavior. -/
@[simps! -fullyApplied]
def transHomeomorph (f : Y ≃ₜ Z) : PartialHomeomorph X Z where
  toPartialEquiv := e.toPartialEquiv.transEquiv f.toEquiv
  continuousOn_toFun := f.continuous.comp_continuousOn e.continuousOn
  continuousOn_invFun := e.continuousOn_symm.comp f.symm.continuous.continuousOn fun _ ↦ id

theorem transHomeomorph_eq_trans (f : Y ≃ₜ Z) :
    e.transHomeomorph f = e.trans f.toPartialHomeomorph :=
  toPartialEquiv_injective <| PartialEquiv.transEquiv_eq_trans _ _

end PartialHomeomorph

namespace Homeomorph

@[simp]
theorem trans_toPartialHomeomorph (e : X ≃ₜ Y) (e' : Y ≃ₜ Z) :
    (e.trans e').toPartialHomeomorph = e.toPartialHomeomorph.trans e'.toPartialHomeomorph :=
  PartialHomeomorph.toPartialEquiv_injective <| Equiv.trans_toPartialEquiv _ _

/-- Precompose a partial homeomorphism with a homeomorphism.
We modify the source and target to have better definitional behavior. -/
@[simps! -fullyApplied]
def transPartialHomeomorph (e : X ≃ₜ Y) (f : PartialHomeomorph Y Z) : PartialHomeomorph X Z where
  toPartialEquiv := e.toEquiv.transPartialEquiv f.toPartialEquiv
  continuousOn_toFun := f.continuousOn.comp e.continuous.continuousOn fun _ ↦ id
  continuousOn_invFun := e.symm.continuous.comp_continuousOn f.continuousOn_symm

theorem transPartialHomeomorph_eq_trans (e : X ≃ₜ Y) (f : PartialHomeomorph Y Z) :
    e.transPartialHomeomorph f = e.toPartialHomeomorph.trans f :=
  PartialHomeomorph.toPartialEquiv_injective <| Equiv.transPartialEquiv_eq_trans _ _

end Homeomorph
