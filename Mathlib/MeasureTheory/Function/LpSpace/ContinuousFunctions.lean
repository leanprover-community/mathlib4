/-
Copyright (c) 2020 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Sébastien Gouëzel
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Continuous functions in Lp space

When `X` is a topological space equipped with a finite Borel measure, there is a bounded linear map
from the normed space of bounded continuous functions (`X →ᵇ E`) to `Lp E p μ`. We construct this
as `BoundedContinuousFunction.toLp`.
-/

@[expose] public section

open BoundedContinuousFunction MeasureTheory Filter
open scoped ENNReal

variable {X E : Type*} {m0 : MeasurableSpace X} {p : ℝ≥0∞} {μ : Measure X}
  [TopologicalSpace X] [BorelSpace X] [NormedAddCommGroup E] [SecondCountableTopologyEither X E]

variable (E p μ) in
/-- An additive subgroup of `Lp E p μ`, consisting of the equivalence classes which contain a
bounded continuous representative. -/
noncomputable def MeasureTheory.Lp.boundedContinuousFunction : AddSubgroup (Lp E p μ) :=
  AddSubgroup.addSubgroupOf
    ((ContinuousMap.toAEEqFunAddHom μ).comp (toContinuousMapAddMonoidHom X E)).range (Lp E p μ)

/-- By definition, the elements of `Lp.boundedContinuousFunction E p μ` are the elements of
`Lp E p μ` which contain a bounded continuous representative. -/
theorem MeasureTheory.Lp.mem_boundedContinuousFunction_iff {f : Lp E p μ} :
    f ∈ MeasureTheory.Lp.boundedContinuousFunction E p μ ↔
      ∃ f₀ : X →ᵇ E, f₀.toContinuousMap.toAEEqFun μ = (f : X →ₘ[μ] E) :=
  AddSubgroup.mem_addSubgroupOf

namespace BoundedContinuousFunction

/-- A bounded continuous function is in `L∞`. -/
theorem memLp_top (f : X →ᵇ E) : MemLp f ⊤ μ := by
  rw [memLp_exponent_top (by fun_prop)]
  exact eLpNormEssSup_lt_top_of_ae_bound <| univ_mem' (id norm_coe_le_norm f)

variable {𝕜 F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace 𝕜 E]
  [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

/-- Multiplication with a bounded function is a continuous linear map on `Lp` functions. -/
noncomputable
def holderL [Fact (1 ≤ p)] (B : E →L[𝕜] F →L[𝕜] G) (g : X →ᵇ E) : Lp F p μ →L[𝕜] Lp G p μ :=
    B.holderL μ ⊤ p p (g.memLp_top.toLp)

theorem holderL_ae [Fact (1 ≤ p)] (B : E →L[𝕜] F →L[𝕜] G) (g : X →ᵇ E) (f : Lp F p μ) :
    g.holderL B f =ᵐ[μ] fun x ↦ B (g x) (f x) := by
  have : ∞.HolderTriple p p := by infer_instance
  filter_upwards [B.coeFn_holder (hpqr := this) g.memLp_top.toLp f,
    g.memLp_top.coeFn_toLp] with x hfg hg
  simp [holderL, hfg, hg]

variable [IsFiniteMeasure μ]

/-- A bounded continuous function on a finite-measure space is in `Lp`. -/
theorem mem_Lp (f : X →ᵇ E) : f.toContinuousMap.toAEEqFun μ ∈ Lp E p μ := by
  refine Lp.mem_Lp_of_ae_bound ‖f‖ ?_
  filter_upwards [f.toContinuousMap.coeFn_toAEEqFun μ] with x _
  convert f.norm_coe_le_norm x using 2

/-- The `Lp`-norm of a bounded continuous function is at most a constant (depending on the measure
of the whole space) times its sup-norm. -/
theorem Lp_nnNorm_le (f : X →ᵇ E) :
    ‖(⟨f.toContinuousMap.toAEEqFun μ, mem_Lp f⟩ : Lp E p μ)‖₊ ≤
      measureUnivNNReal μ ^ p.toReal⁻¹ * ‖f‖₊ := by
  apply Lp.nnNorm_le_of_ae_bound
  refine (f.toContinuousMap.coeFn_toAEEqFun μ).mono ?_
  intro x hx
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
  convert f.norm_coe_le_norm x using 2

@[deprecated (since := "2026-10-31")] alias Lp_nnnorm_le := Lp_nnNorm_le

/-- The `Lp`-norm of a bounded continuous function is at most a constant (depending on the measure
of the whole space) times its sup-norm. -/
theorem Lp_norm_le (f : X →ᵇ E) :
    ‖(⟨f.toContinuousMap.toAEEqFun μ, mem_Lp f⟩ : Lp E p μ)‖ ≤
      measureUnivNNReal μ ^ p.toReal⁻¹ * ‖f‖ :=
  Lp_nnNorm_le f

variable (p μ)

/-- The normed group homomorphism of considering a bounded continuous function on a finite-measure
space as an element of `Lp`. -/
def toLpHom [Fact (1 ≤ p)] : NormedAddGroupHom (X →ᵇ E) (Lp E p μ) :=
  { AddMonoidHom.codRestrict ((ContinuousMap.toAEEqFunAddHom μ).comp
    (toContinuousMapAddMonoidHom X E)) (Lp E p μ) mem_Lp with
    bound' := ⟨_, Lp_norm_le⟩ }

theorem range_toLpHom [Fact (1 ≤ p)] :
    ((toLpHom p μ).range : AddSubgroup (Lp E p μ)) =
      MeasureTheory.Lp.boundedContinuousFunction E p μ := by
  symm
  exact AddMonoidHom.addSubgroupOf_range_eq_of_le
      ((ContinuousMap.toAEEqFunAddHom μ).comp (toContinuousMapAddMonoidHom X E))
      (by rintro - ⟨f, rfl⟩; exact mem_Lp f : _ ≤ Lp E p μ)

variable (𝕜 : Type*) [Fact (1 ≤ p)] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The bounded linear map of considering a bounded continuous function on a finite-measure space
as an element of `Lp`. -/
noncomputable def toLp : (X →ᵇ E) →L[𝕜] Lp E p μ :=
  LinearMap.mkContinuous
    (LinearMap.codRestrict (Lp.LpSubmodule 𝕜 E p μ)
      ((ContinuousMap.toAEEqFunLinearMap μ).comp (toContinuousMapLinearMap X E 𝕜)) mem_Lp)
    _ Lp_norm_le

theorem coeFn_toLp (f : X →ᵇ E) :
    toLp (E := E) p μ 𝕜 f =ᵐ[μ] f :=
  AEEqFun.coeFn_mk f _

variable {𝕜}

theorem range_toLp :
    (toLp p μ 𝕜 : (X →ᵇ E) →L[𝕜] Lp E p μ).range.toAddSubgroup =
      MeasureTheory.Lp.boundedContinuousFunction E p μ :=
  range_toLpHom p μ

variable {p}

theorem toLp_norm_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] :
    ‖(toLp p μ 𝕜 : (X →ᵇ E) →L[𝕜] Lp E p μ)‖ ≤ measureUnivNNReal μ ^ p.toReal⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (measureUnivNNReal μ ^ p.toReal⁻¹).coe_nonneg _

theorem toLp_inj {f g : X →ᵇ E} [μ.IsOpenPosMeasure] :
    toLp (E := E) p μ 𝕜 f = toLp (E := E) p μ 𝕜 g ↔ f = g := by
  refine ⟨fun h => ?_, by tauto⟩
  rw [← DFunLike.coe_fn_eq, ← (map_continuous f).ae_eq_iff_eq μ (map_continuous g)]
  refine (coeFn_toLp p μ 𝕜 f).symm.trans (EventuallyEq.trans ?_ <| coeFn_toLp p μ 𝕜 g)
  rw [h]

theorem toLp_injective [μ.IsOpenPosMeasure] :
    Function.Injective (⇑(toLp p μ 𝕜 : (X →ᵇ E) →L[𝕜] Lp E p μ)) :=
  fun _f _g hfg => (toLp_inj μ).mp hfg

end BoundedContinuousFunction

namespace ContinuousMap

variable [CompactSpace X] [IsFiniteMeasure μ]
variable (𝕜 : Type*) (p μ) [Fact (1 ≤ p)]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- The bounded linear map of considering a continuous function on a compact finite-measure
space `X` as an element of `Lp`.  By definition, the norm on `C(X, E)` is the sup-norm, transferred
from the space `X →ᵇ E` of bounded continuous functions, so this construction is just a matter of
transferring the structure from `BoundedContinuousFunction.toLp` along the isometry. -/
noncomputable def toLp : C(X, E) →L[𝕜] Lp E p μ :=
  (BoundedContinuousFunction.toLp p μ 𝕜).comp
    (linearIsometryBoundedOfCompact X E 𝕜).toContinuousLinearEquiv.toContinuousLinearMap

variable {𝕜}

theorem range_toLp :
    (toLp p μ 𝕜 : C(X, E) →L[𝕜] Lp E p μ).range.toAddSubgroup =
      MeasureTheory.Lp.boundedContinuousFunction E p μ := by
  refine SetLike.ext' ?_
  have := (linearIsometryBoundedOfCompact X E 𝕜).surjective
  convert! Function.Surjective.range_comp this (BoundedContinuousFunction.toLp (E := E) p μ 𝕜)
  rw [← BoundedContinuousFunction.range_toLp p μ (𝕜 := 𝕜), Submodule.coe_toAddSubgroup,
    LinearMap.coe_range, ContinuousLinearMap.coe_coe]

variable {p}

theorem coeFn_toLp (f : C(X, E)) :
    toLp (E := E) p μ 𝕜 f =ᵐ[μ] f :=
  AEEqFun.coeFn_mk f _

theorem toLp_def (f : C(X, E)) :
    toLp (E := E) p μ 𝕜 f =
      BoundedContinuousFunction.toLp (E := E) p μ 𝕜 (linearIsometryBoundedOfCompact X E 𝕜 f) :=
  rfl

@[simp]
theorem toLp_comp_toContinuousMap (f : X →ᵇ E) :
    toLp (E := E) p μ 𝕜 f.toContinuousMap = BoundedContinuousFunction.toLp (E := E) p μ 𝕜 f :=
  rfl

@[simp]
theorem coe_toLp (f : C(X, E)) :
    (toLp (E := E) p μ 𝕜 f : X →ₘ[μ] E) = f.toAEEqFun μ :=
  rfl

theorem toLp_injective [μ.IsOpenPosMeasure] :
    Function.Injective (⇑(toLp p μ 𝕜 : C(X, E) →L[𝕜] Lp E p μ)) :=
  (BoundedContinuousFunction.toLp_injective _).comp (linearIsometryBoundedOfCompact X E 𝕜).injective

theorem toLp_inj {f g : C(X, E)} [μ.IsOpenPosMeasure] :
    toLp (E := E) p μ 𝕜 f = toLp (E := E) p μ 𝕜 g ↔ f = g :=
  (toLp_injective μ).eq_iff

variable {μ}

/-- If a sum of continuous functions `g n` is convergent, and the same sum converges in `Lᵖ` to `h`,
then in fact `g n` converges uniformly to `h`. -/
theorem hasSum_of_hasSum_Lp {β : Type*} [μ.IsOpenPosMeasure]
    {g : β → C(X, E)} {f : C(X, E)} (hg : Summable g)
    (hg2 : HasSum (toLp (E := E) p μ 𝕜 ∘ g) (toLp (E := E) p μ 𝕜 f)) : HasSum g f := by
  convert Summable.hasSum hg
  exact toLp_injective μ (hg2.unique ((toLp p μ 𝕜).hasSum <| Summable.hasSum hg))

variable (μ) {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

theorem toLp_norm_eq_toLp_norm_coe :
    ‖(toLp p μ 𝕜 : C(X, E) →L[𝕜] Lp E p μ)‖ =
      ‖(BoundedContinuousFunction.toLp p μ 𝕜 : (X →ᵇ E) →L[𝕜] Lp E p μ)‖ :=
  ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

/-- Bound for the operator norm of `ContinuousMap.toLp`. -/
theorem toLp_norm_le :
    ‖(toLp p μ 𝕜 : C(X, E) →L[𝕜] Lp E p μ)‖ ≤ measureUnivNNReal μ ^ p.toReal⁻¹ := by
  rw [toLp_norm_eq_toLp_norm_coe]
  exact BoundedContinuousFunction.toLp_norm_le μ

lemma memLp (𝕜' : Type*) [NormedField 𝕜'] [NormedSpace 𝕜' E] (f : C(X, E)) :
    MemLp f p μ := by
  have := Lp.mem_Lp_iff_memLp.mp (Subtype.val_prop (f.toLp p μ 𝕜'))
  rwa [coe_toLp, memLp_congr_ae (coeFn_toAEEqFun _ _)] at this

end ContinuousMap
