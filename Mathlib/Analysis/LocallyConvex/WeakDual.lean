/-
Copyright (c) 2022 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.IsCompatibleDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin

/-!
# Weak Dual in Topological Vector Spaces

We prove that the weak topology induced by a bilinear form `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` is locally
convex and we explicitly give a neighborhood basis in terms of the family of seminorms
`fun x => ‖B x y‖` for `y : F`.

## Main definitions

* `LinearMap.toSeminorm`: turn a linear form `f : E →ₗ[𝕜] 𝕜` into a seminorm `fun x => ‖f x‖`.
* `LinearMap.toSeminormFamily`: turn a bilinear form `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` into a map
  `F → Seminorm 𝕜 E`.

## Main statements

* `LinearMap.IsWeak.hasBasis_nhds_zero`: the seminorm balls of `B.toSeminormFamily` form a
  neighborhood basis of `0` in the weak topology.
* `LinearMap.IsWeak.withSeminorms`: the weak topology is induced by the family of seminorms
  `B.toSeminormFamily`.
* `LinearMap.IsWeak.locallyConvexSpace`: a space endowed with a weak topology is locally convex.
* `LinearMap.IsWeak.isCompatibleDual`: every continuous linear functional on `E` with the weak
  topology induced by `B` is of the form `(B · y)`.

## References

* [Bourbaki, *Topological Vector Spaces*][bourbaki1987]
* [Rudin, *Functional Analysis*][rudin1991]

## Tags

weak dual, seminorm
-/

@[expose] public section

variable {𝕜 E F : Type*}

open scoped Topology

section BilinForm

namespace LinearMap

variable [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Construct a seminorm from a linear form `f : E →ₗ[𝕜] 𝕜` over a normed field `𝕜` by
`fun x => ‖f x‖` -/
def toSeminorm (f : E →ₗ[𝕜] 𝕜) : Seminorm 𝕜 E :=
  (normSeminorm 𝕜 𝕜).comp f

theorem coe_toSeminorm {f : E →ₗ[𝕜] 𝕜} : ⇑f.toSeminorm = fun x => ‖f x‖ :=
  rfl

@[simp]
theorem toSeminorm_apply {f : E →ₗ[𝕜] 𝕜} {x : E} : f.toSeminorm x = ‖f x‖ :=
  rfl

theorem toSeminorm_ball_zero {f : E →ₗ[𝕜] 𝕜} {r : ℝ} :
    Seminorm.ball f.toSeminorm 0 r = { x : E | ‖f x‖ < r } := by
  simp only [Seminorm.ball_zero_eq, toSeminorm_apply]

theorem toSeminorm_comp (f : F →ₗ[𝕜] 𝕜) (g : E →ₗ[𝕜] F) :
    f.toSeminorm.comp g = (f.comp g).toSeminorm := by
  ext
  simp only [Seminorm.comp_apply, toSeminorm_apply, coe_comp, Function.comp_apply]

/-- Construct a family of seminorms from a bilinear form. -/
def toSeminormFamily (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : SeminormFamily 𝕜 E F := fun y =>
  (B.flip y).toSeminorm

@[simp]
theorem toSeminormFamily_apply {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {x y} : (B.toSeminormFamily y) x = ‖B x y‖ :=
  rfl

@[deprecated IsCompatibleDual.toStrongDual_injective_iff +typeChanged (since := "2026-12-07")]
lemma dualEmbedding_injective_of_separatingRight [TopologicalSpace E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    [B.IsWeak] (hr : B.SeparatingRight) : Function.Injective (IsWeak.eval B) := by
  simpa [injective_iff_map_eq_zero, DFunLike.ext_iff]

variable {ι 𝕜 E F : Type*}

open TopologicalSpace

open scoped Topology NNReal

section

section TopologicalRing

variable [Field 𝕜] [t𝕜 : TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [T0Space 𝕜]

/-- A linear functional `φ` is in the span of a collection of linear functionals if and only if `φ`
is continuous with respect to the topology induced by the collection of linear functionals. -/
theorem mem_span_iff_continuous {f : ι → E →ₗ[𝕜] 𝕜} (φ : E →ₗ[𝕜] 𝕜) :
    φ ∈ Submodule.span 𝕜 (Set.range f) ↔ Continuous[⨅ i, induced (f i) t𝕜, t𝕜] φ := by
  let _ := ⨅ i, induced (f i) t𝕜
  refine ⟨Submodule.span_induction
    (Set.forall_mem_range.mpr fun i ↦ continuous_iInf_dom continuous_induced_dom) continuous_zero
    (fun _ _ _ _ ↦ .add) (fun c _ _ h ↦ h.const_smul c), fun hφ ↦ ?_⟩
  have h1 : (φ : E → 𝕜) ⁻¹' {1}ᶜ ∈ 𝓝 (0 : E) :=
    hφ.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by simp))
  obtain ⟨s, hs⟩ := (Filter.mem_iInf_finite _).mp (nhds_iInf (a := (0 : E)) ▸ h1)
  refine Submodule.span_mono (Set.range_comp_subset_range ((↑) : s → ι) f)
    (mem_span_of_iInf_ker_le_ker fun x hx ↦ ?_)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Function.comp_apply] at hx ⊢
  by_contra hφx
  have key : Filter.Tendsto (fun c : 𝕜 ↦ c • x) ⊤ (⨅ i ∈ s, @nhds E (induced (f i) t𝕜) 0) := by
    refine Filter.tendsto_iInf.2 fun i ↦ Filter.tendsto_iInf.2 fun hi ↦ ?_
    simp [nhds_induced, Filter.tendsto_comap_iff, Function.comp_def, hx ⟨i, hi⟩]
  exact key hs ((φ x)⁻¹) (by simp [inv_mul_cancel₀ hφx])

@[deprecated (since := "2026-12-07")]
alias mem_span_iff_continuous_of_finite := mem_span_iff_continuous

variable [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)

section IsWeak

variable [TopologicalSpace E] [hB : B.IsWeak]

/-- The Weak Representation Theorem: Every continuous functional on `E` endowed with
the `σ(E, F; B)`-topology is of the form `x ↦ B(x, y)` for some `y : F`. -/
instance IsWeak.isCompatibleDual : B.IsCompatibleDual where
  range_flip := by
    ext g
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨IsWeak.eval B y, rfl⟩
    · rintro ⟨f, rfl⟩
      have : f.toLinearMap ∈
          Submodule.span 𝕜 (ContinuousLinearMap.coeLM 𝕜 ∘ₗ IsWeak.eval B).range := by
        simpa [coe_range, mem_span_iff_continuous, continuous_iff_le_induced, ← induced_to_pi]
          using hB.eq_induced ▸ f.continuous.le_induced
      obtain ⟨y, rfl⟩ : ∃ y, IsWeak.eval B y = f := by simpa
      exact ⟨y, rfl⟩

@[deprecated IsCompatibleDual.toStrongDual_surjective +typeChanged (since := "2026-12-07")]
theorem dualEmbedding_surjective : Function.Surjective (IsWeak.eval B) :=
  IsCompatibleDual.toStrongDual_surjective B

/-- When `B` is right-separating, `F` is linearly equivalent to the strong dual of `E` with the
weak topology. -/
@[deprecated IsCompatibleDual.equiv +typeChanged (since := "2026-12-07")]
noncomputable def rightDualEquiv (hr : B.SeparatingRight) : F ≃ₗ[𝕜] StrongDual 𝕜 E :=
  IsCompatibleDual.equiv B hr.flip_injective

end IsWeak

/-- When `B` is left-separating, `E` is linearly equivalent to the strong dual of `F` with the
weak topology. -/
@[deprecated IsCompatibleDual.equiv +typeChanged (since := "2026-12-07")]
noncomputable def leftDualEquiv [TopologicalSpace F] [B.flip.IsWeak] (hl : B.SeparatingLeft) :
    E ≃ₗ[𝕜] StrongDual 𝕜 F :=
  IsCompatibleDual.equiv B.flip hl.injective

end TopologicalRing

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

theorem mem_span_iff_bound {f : ι → E →ₗ[𝕜] 𝕜} (φ : E →ₗ[𝕜] 𝕜) :
    φ ∈ Submodule.span 𝕜 (Set.range f) ↔
    ∃ s : Finset ι, ∃ c : ℝ≥0, φ.toSeminorm ≤
      c • (s.sup fun i ↦ (f i).toSeminorm) := by
  let t𝕜 : TopologicalSpace 𝕜 := inferInstance
  let t := ⨅ i, induced (f i) t𝕜
  have : IsTopologicalAddGroup E := isTopologicalAddGroup_iInf fun _ ↦
    isTopologicalAddGroup_induced _
  have : WithSeminorms (fun i ↦ (f i).toSeminorm) := by
    simp_rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, nhds_iInf, nhds_induced, map_zero,
      ← comap_norm_nhds_zero (E := 𝕜), Filter.comap_comap]
    rfl
  rw [LinearMap.mem_span_iff_continuous]
  constructor <;> intro H
  · rw [WithSeminorms.continuous_iff_continuous_comp (norm_withSeminorms 𝕜 𝕜), forall_const] at H
    rcases Seminorm.bound_of_continuous this _ H with ⟨s, C, -, hC⟩
    exact ⟨s, C, hC⟩
  · exact WithSeminorms.continuous_normedSpace_rng _ this _ H

end NontriviallyNormedField

end

end LinearMap

end BilinForm

section Topology

variable [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

theorem LinearMap.IsWeak.withSeminorms [TopologicalSpace E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    [hB : B.IsWeak] : WithSeminorms (B.toSeminormFamily : F → Seminorm 𝕜 E) :=
  let e : F ≃ (Σ _ : F, Unit) := .symm <| .sigmaUnique _ _
  hB.eq_induced ▸ withSeminorms_induced (withSeminorms_pi (fun _ ↦ norm_withSeminorms 𝕜 𝕜))
    (LinearMap.ltoFun 𝕜 F 𝕜 𝕜 ∘ₗ B : E →ₗ[𝕜] (F → 𝕜)) |>.congr_equiv e

theorem LinearMap.IsWeak.hasBasis_nhds_zero [TopologicalSpace E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    [B.IsWeak] : (𝓝 (0 : E)).HasBasis (· ∈ B.toSeminormFamily.basisSets) _root_.id :=
  IsWeak.withSeminorms B |>.hasBasis

@[deprecated LinearMap.IsWeak.withSeminorms
  "This abuses the definitional equality `WeakBilin B = E`. \
  Use `LinearMap.IsWeak.withSeminorms (WeakBilin.pairing B)` instead."
  +typeChanged (since := "2026-12-07")]
theorem LinearMap.weakBilin_withSeminorms (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    WithSeminorms (LinearMap.toSeminormFamily B : F → Seminorm 𝕜 (WeakBilin B)) :=
  IsWeak.withSeminorms (WeakBilin.pairing B)

@[deprecated LinearMap.IsWeak.hasBasis_nhds_zero
  "This abuses the definitional equality `WeakBilin B = E`. \
  Use `LinearMap.IsWeak.hasBasis_nhds_zero (WeakBilin.pairing B)` instead."
  +typeChanged (since := "2026-12-07")]
theorem LinearMap.hasBasis_weakBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    (𝓝 (0 : WeakBilin B)).HasBasis (· ∈ B.toSeminormFamily.basisSets) _root_.id :=
  IsWeak.hasBasis_nhds_zero (WeakBilin.pairing B)

end Topology

section LocallyConvex

variable [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
variable [NormedSpace ℝ 𝕜] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Not an instance, since `B` cannot be inferred. -/
theorem LinearMap.IsWeak.locallyConvexSpace [TopologicalSpace E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    [B.IsWeak] : LocallyConvexSpace ℝ E :=
  IsWeak.withSeminorms B |>.toLocallyConvexSpace

instance WeakBilin.locallyConvexSpace {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} :
    LocallyConvexSpace ℝ (WeakBilin B) :=
  LinearMap.IsWeak.locallyConvexSpace (WeakBilin.pairing B)

end LocallyConvex
