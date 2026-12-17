/-
Copyright (c) 2019 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Sébastien Gouëzel, Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.ToUniv

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The derivative of bounded linear maps

For detailed documentation of the Fréchet derivative,
see the module docstring of `Mathlib/Analysis/Calculus/FDeriv/Basic.lean`.

This file contains the usual formulas (and existence assertions)
for the derivative of continuous linear maps, both bundled and unbundled.

We also prove versions of the chain rule when one of the maps is a continuous linear map.
-/

public section

open Asymptotics

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-!
## Bundled continuous linear maps

There are currently two variants of these in mathlib, the bundled version
(named `ContinuousLinearMap`, and denoted `E →L[𝕜] F`, works for topological vector spaces),
and the unbundled version (with a predicate `IsBoundedLinearMap`, requires normed spaces).
This section deals with the first form, see below for the unbundled version
-/

section Basic
variable (f : E →L[𝕜] F) {x : E} {s : Set E} {L : Filter (E × E)}

protected theorem hasFDerivAtFilter : HasFDerivAtFilter f f L :=
  .of_isLittleOTVS <| (IsLittleOTVS.zero _ _).congr_left fun x => by
    simp only [f.map_sub, sub_self, Pi.zero_apply]

@[fun_prop]
protected theorem hasStrictFDerivAt : HasStrictFDerivAt f f x :=
  f.hasFDerivAtFilter

@[to_univ hasFDerivAt (attr := fun_prop)]
protected theorem hasFDerivWithinAt : HasFDerivWithinAt f f s x :=
  f.hasFDerivAtFilter

@[to_univ differentiableAt (attr := fun_prop)]
protected theorem differentiableWithinAt : DifferentiableWithinAt 𝕜 f s x :=
  f.hasFDerivWithinAt.differentiableWithinAt

attribute [simp] ContinuousLinearMap.differentiableAt

@[to_univ differentiable (attr := fun_prop)]
protected theorem differentiableOn : DifferentiableOn 𝕜 f s :=
  fun _ _ ↦ f.differentiableWithinAt

attribute [simp] ContinuousLinearMap.differentiable

variable [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F] [T2Space F]

@[to_univ fderiv (drop := hxs)]
protected theorem fderivWithin (hxs : UniqueDiffWithinAt 𝕜 s x) :
    fderivWithin 𝕜 f s x = f :=
  f.hasFDerivWithinAt.fderivWithin hxs

attribute [simp] ContinuousLinearMap.fderiv

end Basic

end ContinuousLinearMap

/-!
## Chain rule for a composition with a continuous linear map

The chain rule says that given two differentiable functions `g` and `f`,
the function `g ∘ f` is differentiable too, with derivative `g' ∘L f'`.

The theorems below deal with the special cases
when one of the two functions is a continuous linear map.

These are explicitly not tagged `@[fun_prop]` because
`fun_prop` can already prove them with more general lemmas,
and this would only slow it down in failing situations.
-/

section CompLeft
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
variable {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
variable (g : F →L[𝕜] G) {f : E → F} {f' : E →L[𝕜] F} {s : Set E} {x : E} {L : Filter (E × E)}

namespace ContinuousLinearMap

theorem comp_hasFDerivAtFilter (hf : HasFDerivAtFilter f f' L) :
    HasFDerivAtFilter (g ∘ f) (g ∘L f') L :=
  .of_isLittleOTVS <| by
    simpa [Function.comp_def] using g.isBigOTVS_comp.trans_isLittleOTVS hf.isLittleOTVS

theorem comp_hasStrictFDerivAt (hf : HasStrictFDerivAt f f' x) :
    HasStrictFDerivAt (g ∘ f) (g ∘L f') x :=
  g.comp_hasFDerivAtFilter hf

@[to_univ comp_hasFDerivAt]
theorem comp_hasFDerivWithinAt (hf : HasFDerivWithinAt f f' s x) :
    HasFDerivWithinAt (g ∘ f) (g ∘L f') s x :=
  g.comp_hasFDerivAtFilter hf

@[to_univ comp_differentiableAt]
theorem comp_differentiableWithinAt (hf : DifferentiableWithinAt 𝕜 f s x) :
    DifferentiableWithinAt 𝕜 (g ∘ f) s x :=
  g.comp_hasFDerivWithinAt hf.hasFDerivWithinAt |>.differentiableWithinAt

@[to_univ comp_differentiable]
theorem comp_differentiableOn (hf : DifferentiableOn 𝕜 f s) : DifferentiableOn 𝕜 (g ∘ f) s :=
  fun x hx ↦ g.comp_differentiableWithinAt (hf x hx)

variable [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd G] [ContinuousSMul 𝕜 G] [T2Space G]

@[to_univ fderiv_comp_left (drop := hs)]
theorem fderivWithin_comp_left (hf : DifferentiableWithinAt 𝕜 f s x)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    fderivWithin 𝕜 (g ∘ f) s x = g ∘L fderivWithin 𝕜 f s x :=
  g.comp_hasFDerivWithinAt hf.hasFDerivWithinAt |>.fderivWithin hs

end ContinuousLinearMap

end CompLeft

section CompRight
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
variable {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
variable {g : F → G} {g' : F →L[𝕜] G} {x : E} {y : F} {s : Set E} {t : Set F}
variable (f : E →L[𝕜] F)

theorem HasFDerivAtFilter.comp_continuousLinearMap {L : Filter (F × F)} {L' : Filter (E × E)}
    (h : HasFDerivAtFilter g g' L) (hf : Filter.Tendsto (Prod.map f f) L' L) :
    HasFDerivAtFilter (g ∘ f) (g' ∘L f) L' :=
  .of_isLittleOTVS <| calc
    (fun x ↦ g (f x.1) - g (f x.2) - g' (f (x.1 - x.2))) =o[𝕜; L'] (fun x ↦ f x.1 - f x.2) := by
      simpa [Function.comp_def] using h.isLittleOTVS.comp_tendsto hf
    _ =O[𝕜; L'] fun x ↦ x.1 - x.2 := by
      simpa [Function.comp_def] using f.isBigOTVS_comp (f := fun x : E × E ↦ x.1 - x.2)

theorem HasStrictFDerivAt.comp_continuousLinearMap_of_eq (h : HasStrictFDerivAt g g' y)
    (hxy : f x = y) : HasStrictFDerivAt (g ∘ f) (g' ∘L f) x :=
  HasFDerivAtFilter.comp_continuousLinearMap f h <|
    (f.continuous.tendsto' x y hxy).prodMap_nhds (f.continuous.tendsto' x y hxy)

theorem HasStrictFDerivAt.comp_continuousLinearMap (x : E) (h : HasStrictFDerivAt g g' (f x)) :
    HasStrictFDerivAt (g ∘ f) (g' ∘L f) x :=
  h.comp_continuousLinearMap_of_eq f rfl

@[to_univ (sets := s t) (drop := hst)]
theorem HasFDerivWithinAt.comp_continuousLinearMap_of_eq (h : HasFDerivWithinAt g g' t y)
    (hxy : f x = y) (hst : Set.MapsTo f s t) :
    HasFDerivWithinAt (g ∘ f) (g' ∘L f) s x := by
  subst y
  refine HasFDerivAtFilter.comp_continuousLinearMap f h ?_
  refine f.continuous.continuousWithinAt.tendsto_nhdsWithin hst |>.prodMap ?_
  simp

@[to_univ (sets := s t) (drop := hst)]
theorem HasFDerivWithinAt.comp_continuousLinearMap (x : E) (h : HasFDerivWithinAt g g' t (f x))
    (hst : Set.MapsTo f s t) : HasFDerivWithinAt (g ∘ f) (g' ∘L f) s x :=
  h.comp_continuousLinearMap_of_eq f rfl hst

@[to_univ (sets := s t) (drop := hst)]
theorem DifferentiableWithinAt.comp_continuousLinearMap (x : E)
    (h : DifferentiableWithinAt 𝕜 g t (f x)) (hst : Set.MapsTo f s t) :
    DifferentiableWithinAt 𝕜 (g ∘ f) s x :=
  (h.hasFDerivWithinAt.comp_continuousLinearMap f x hst).differentiableWithinAt

@[to_univ (sets := s t) (drop := hst)]
theorem DifferentiableOn.comp_continuousLinearMap (h : DifferentiableOn 𝕜 g t)
    (hst : Set.MapsTo f s t) : DifferentiableOn 𝕜 (g ∘ f) s :=
  fun x hx ↦ (h _ (hst hx)).comp_continuousLinearMap f x hst

end CompRight

/-! ## Unbundled continuous linear maps -/

namespace IsBoundedLinearMap
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {f : E → F}
variable {x : E}
variable {s : Set E}
variable {L : Filter (E × E)}

theorem hasFDerivAtFilter (h : IsBoundedLinearMap 𝕜 f) :
    HasFDerivAtFilter f h.toContinuousLinearMap L :=
  h.toContinuousLinearMap.hasFDerivAtFilter

@[to_univ hasFDerivAt (attr := fun_prop)]
theorem hasFDerivWithinAt (h : IsBoundedLinearMap 𝕜 f) :
    HasFDerivWithinAt f h.toContinuousLinearMap s x :=
  h.hasFDerivAtFilter

@[to_univ differentiableAt (attr := fun_prop)]
theorem differentiableWithinAt (h : IsBoundedLinearMap 𝕜 f) :
    DifferentiableWithinAt 𝕜 f s x :=
  h.hasFDerivWithinAt.differentiableWithinAt

@[to_univ fderiv (drop := hxs)]
protected theorem fderivWithin (h : IsBoundedLinearMap 𝕜 f)
    (hxs : UniqueDiffWithinAt 𝕜 s x) : fderivWithin 𝕜 f s x = h.toContinuousLinearMap :=
  h.hasFDerivWithinAt.fderivWithin hxs

@[to_univ differentiable (attr := fun_prop)]
theorem differentiableOn (h : IsBoundedLinearMap 𝕜 f) : DifferentiableOn 𝕜 f s :=
  fun _ _ ↦ h.differentiableWithinAt

end IsBoundedLinearMap
