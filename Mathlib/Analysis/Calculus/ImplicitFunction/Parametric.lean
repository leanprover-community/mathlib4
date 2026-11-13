/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.Implicit

/-!
# Implicit function theorem for a parametric family of functions

Implicit function theorem says that a strictly differentiable function
with a surjective Fréchet derivative is conjugate
to a linear projection along the kernel of the derivative.
The smoothness of the conjugating map is the same as the smoothness of the original function.

In Mathlib, the theorem is formalized using an auxiliary structure `ImplicitFunctionData`
that allows us to explicitly choose a linear projection of the domain
onto the kernel of the derivative.

In this file we provide a constructor for `ImplicitFunctionData` that works well
for parametrized families of functions.

Namely, let `f : E × F → G` be a function with strict Fréchet derivative `f'` at `a`
such that the partial derivative `∂f/∂y = f' ∘L .inr 𝕜 E F` with respect to the second argument
is surjective.
Given a continuous linear equivalence `e : K × C ≃L[𝕜] F` that maps `K × {0}`
onto the kernel of `∂f/∂y`,
one can find an implicit function that preserves the first coordinate.

In these settings, we think about this function as a family of functions indexed by `x : X`,
so we can think about this construction as simultaneous application of the implicit function theorem
to all the functions `fun y ↦ f (x, y)` with some extra guarantees
about dependency on the parameter.

-/

@[expose] public noncomputable section

open scoped Topology

variable {𝕜 E F G K C : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup K] [NormedSpace 𝕜 K] [CompleteSpace K]
  [NormedAddCommGroup C] [NormedSpace 𝕜 C]

namespace ImplicitFunctionData

/-- A constructor for `ImplicitFunctionData` that allows us to simultaneously apply the theorem
to an indexed family of functions.

The kernel of the partial derivative `∂f/∂y = f' ∘L .inr 𝕜 E F` is identified with `K`
using a continuous linear equivalence `e : (K × C) ≃L[𝕜] F` that maps `K ×ˢ 0` onto this kernel. -/
@[simps -fullyApplied leftFun leftDeriv pt, simps -isSimp rightFun rightDeriv]
def parametric
    (f : E × F → G) (f' : E × F →L[𝕜] G) (a : E × F) (hfa : HasStrictFDerivAt f f' a)
    (hdf : Submodule.map (f' : E × F →ₗ[𝕜] G) (.snd 𝕜 E F) = ⊤) (e : (K × C) ≃L[𝕜] F)
    (he : (Submodule.fst 𝕜 K C).map (e : K × C →ₗ[𝕜] F) =
      ((f' : E × F →ₗ[𝕜] G) ∘ₗ .inr 𝕜 E F).ker) :
    ImplicitFunctionData 𝕜 (E × F) G (E × K) where
  leftFun := f
  leftDeriv := f'
  hasStrictFDerivAt_leftFun := hfa
  rightFun := Prod.map id fun y ↦ (e.symm y).1
  rightDeriv := .prodMap (.id 𝕜 E) (.fst 𝕜 K C ∘L (e.symm : F →L[𝕜] K × C))
  hasStrictFDerivAt_rightFun :=
    ContinuousLinearMap.hasStrictFDerivAt
      (.prodMap (.id 𝕜 E) (.fst 𝕜 K C ∘L (e.symm : F →L[𝕜] K × C)))
  pt := a
  range_leftDeriv := by grw [← LinearMap.map_le_range, hdf]
  range_rightDeriv := LinearMap.range_eq_top.2 fun ⟨x, k⟩ ↦ ⟨(x, e (k, 0)), by simp⟩
  isCompl_ker := by
    suffices IsCompl (f' : E × F →ₗ[𝕜] G).ker
        (.prod ⊥ ((Submodule.snd 𝕜 K C).map (e : K × C →ₗ[𝕜] F))) by
      simpa [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]
    apply Submodule.isCompl_prod_right
    · convert isCompl_top_bot
      rw [LinearMap.map_fst_ker_eq_top, hdf]
      exact le_top
    · rw [← LinearMap.ker_comp, ← he]
      exact Submodule.isCompl_map e.toLinearEquiv (Submodule.isCompl_fst_snd ..)

variable {f : E × F → G} {f' : E × F →L[𝕜] G} {a : E × F} {e : (K × C) ≃L[𝕜] F}

@[simp]
theorem rightDeriv_parametric_apply (hfa : HasStrictFDerivAt f f' a)
    (hdf : Submodule.map (f' : E × F →ₗ[𝕜] G) (.snd 𝕜 E F) = ⊤)
    (he : (Submodule.fst 𝕜 K C).map (e : K × C →ₗ[𝕜] F) =
      ((f' : E × F →ₗ[𝕜] G) ∘ₗ .inr 𝕜 E F).ker) (z : E × F) :
    (parametric f f' a hfa hdf e he).rightDeriv z = (z.1, (e.symm z.2).1) :=
  rfl

@[simp]
theorem rightFun_parametric_apply (hfa : HasStrictFDerivAt f f' a)
    (hdf : Submodule.map (f' : E × F →ₗ[𝕜] G) (.snd 𝕜 E F) = ⊤)
    (he : (Submodule.fst 𝕜 K C).map (e : K × C →ₗ[𝕜] F) =
      ((f' : E × F →ₗ[𝕜] G) ∘ₗ .inr 𝕜 E F).ker) (z : E × F) :
    (parametric f f' a hfa hdf e he).rightFun z = (z.1, (e.symm z.2).1) :=
  rfl

theorem fst_implicitFunction_parametric_eventuallyEq_fst_snd (hfa : HasStrictFDerivAt f f' a)
    (hdf : Submodule.map (f' : E × F →ₗ[𝕜] G) (.snd 𝕜 E F) = ⊤)
    (he : (Submodule.fst 𝕜 K C).map (e : K × C →ₗ[𝕜] F) =
      ((f' : E × F →ₗ[𝕜] G) ∘ₗ .inr 𝕜 E F).ker) :
    letI φ := (parametric f f' a hfa hdf e he).implicitFunction
    (fun z ↦ (φ z.1 z.2).fst) =ᶠ[𝓝 (f a, a.1, (e.symm a.2).1)] fun z ↦ z.2.1 := by
  simpa [Filter.EventuallyEq] using Filter.EventuallyEq.fun_comp
    (parametric f f' a hfa hdf e he).rightFun_implicitFunction (·.1)

theorem fst_implicitFunction_parametric_eventuallyEq_fst (hfa : HasStrictFDerivAt f f' a)
    (hdf : Submodule.map (f' : E × F →ₗ[𝕜] G) (.snd 𝕜 E F) = ⊤)
    (he : (Submodule.fst 𝕜 K C).map (e : K × C →ₗ[𝕜] F) =
      ((f' : E × F →ₗ[𝕜] G) ∘ₗ .inr 𝕜 E F).ker) :
    letI φ := (parametric f f' a hfa hdf e he).implicitFunction
    (fun z ↦ (φ (f a) z).fst) =ᶠ[𝓝 (a.1, (e.symm a.2).1)] Prod.fst :=
  fst_implicitFunction_parametric_eventuallyEq_fst_snd hfa hdf he
    |>.comp_tendsto (tendsto_const_nhds.prodMk_nhds Filter.tendsto_id)

theorem apply_implicitFunction_parametric_eventuallyEq_fst (hfa : HasStrictFDerivAt f f' a)
    (hdf : Submodule.map (f' : E × F →ₗ[𝕜] G) (.snd 𝕜 E F) = ⊤)
    (he : (Submodule.fst 𝕜 K C).map (e : K × C →ₗ[𝕜] F) =
      ((f' : E × F →ₗ[𝕜] G) ∘ₗ .inr 𝕜 E F).ker) :
    letI φ := (parametric f f' a hfa hdf e he).implicitFunction
    (fun z ↦ f (φ z.1 z.2)) =ᶠ[𝓝 (f a, a.1, (e.symm a.2).1)] Prod.fst := by
  simpa [Filter.EventuallyEq] using (parametric f f' a hfa hdf e he).leftFun_implicitFunction

theorem apply_implicitFunction_parametric_eventuallyEq_const (hfa : HasStrictFDerivAt f f' a)
    (hdf : Submodule.map (f' : E × F →ₗ[𝕜] G) (.snd 𝕜 E F) = ⊤)
    (he : (Submodule.fst 𝕜 K C).map (e : K × C →ₗ[𝕜] F) =
      ((f' : E × F →ₗ[𝕜] G) ∘ₗ .inr 𝕜 E F).ker) :
    letI φ := (parametric f f' a hfa hdf e he).implicitFunction
    (fun z ↦ f (φ (f a) z)) =ᶠ[𝓝 (a.1, (e.symm a.2).1)] fun _ ↦ f a :=
  apply_implicitFunction_parametric_eventuallyEq_fst hfa hdf he
    |>.comp_tendsto (tendsto_const_nhds.prodMk_nhds Filter.tendsto_id)

end ImplicitFunctionData
