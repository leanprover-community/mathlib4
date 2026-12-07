/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Semicontinuity.Michael

/-!
# The Bartle–Graves theorem

This file proves the Bartle–Graves continuous selection theorem for continuous linear maps between
Banach spaces over `𝕜` (`[RCLike 𝕜]`): every open (in particular, surjective) continuous linear map
`f : E →L[𝕜] F` from a Banach space `E` to a normed space `F` admits a continuous (in general
nonlinear) right inverse `s : f.NonlinearRightInverse`, and consequently `E` is homeomorphic to
`LinearMap.ker (f : E →ₗ[𝕜] F) × F`. In particular, for any closed submodule `Y` of a Banach space
`E`, `E ≃ₜ Y × (E ⧸ Y)`.

The proof reduces from `𝕜` to `ℝ`, proves a linear norm-bounded lifting estimate from openness of
`f`, verifies lower hemicontinuity of the set-valued correspondence
`y ↦ f ⁻¹' {y} ∩ Metric.closedBall 0 (C' * ‖y‖)`, and applies Michael's selection theorem
(`LowerHemicontinuous.exists_continuous_selection`).

## Main results

* `ContinuousLinearMap.homeomorphKerProd`: any continuous right inverse to a continuous semilinear
  map `f : E →SL[σ] F` induces a homeomorphism `E ≃ₜ LinearMap.ker (f : E →ₛₗ[σ] F) × F`.
* `ContinuousLinearMap.exists_continuous_nonlinearRightInverse_of_isOpenMap`: every open
  continuous linear map from a Banach space to a normed space over `𝕜` (`[RCLike 𝕜]`) admits a
  continuous `NonlinearRightInverse`.
* `ContinuousLinearMap.exists_continuous_nonlinearRightInverse`: every surjective continuous linear
  map between Banach spaces over `𝕜` admits a continuous `NonlinearRightInverse`.
* `ContinuousLinearMap.nonempty_homeomorph_ker_prod_of_isOpenMap`: existence of
  `E ≃ₜ LinearMap.ker (f : E →ₗ[𝕜] F) × F` for every open continuous linear map from a Banach
  space to a normed space.
* `ContinuousLinearMap.nonempty_homeomorph_ker_prod`: existence of
  `E ≃ₜ LinearMap.ker (f : E →ₗ[𝕜] F) × F` for every surjective continuous linear map between
  Banach spaces.
* `Submodule.nonempty_homeomorph_prod_quotient`: Bartle–Graves topological splitting
  `Nonempty (E ≃ₜ Y × (E ⧸ Y))` for every closed submodule `Y` of a Banach space `E`.

## References

* R. G. Bartle and L. M. Graves, *Mappings between function spaces*, Trans. Amer. Math. Soc.
  **72** (1952), 400–413.
-/

public section

open Function Metric Set Filter Topology

namespace ContinuousLinearMap

section Real

private lemma exists_preimage_norm_le_of_isOpenMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (hf : IsOpenMap f) :
    ∃ C > (0 : ℝ), ∀ y : F, ∃ x : E, f x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp (hf _ Metric.isOpen_ball) 0
    ⟨0, Metric.mem_ball_self zero_lt_one, f.map_zero⟩
  refine ⟨2 / r, by positivity, fun y => ?_⟩
  by_cases hy : y = 0
  · subst hy
    exact ⟨0, by simp, by simp⟩
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let t : ℝ := r / 2 / ‖y‖
    have ht_pos : 0 < t := by positivity
    have hty_mem : t • y ∈ Metric.ball (0 : F) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖y‖ = r / 2 := div_mul_cancel₀ _ hy_pos.ne'
        _ < r := half_lt_self hr_pos
    obtain ⟨u, hu_mem, hfu⟩ := hr hty_mem
    refine ⟨t⁻¹ • u, by simp [map_smul, hfu, inv_smul_smul₀ ht_pos.ne'], ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    calc t⁻¹ * ‖u‖ ≤ t⁻¹ * 1 := by gcongr; exact (mem_ball_zero_iff.mp hu_mem).le
      _ = 2 / r * ‖y‖ := by dsimp [t]; field_simp

private lemma preimage_inter_closedBall_mem_nhds_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) {C C' : ℝ} (hCC' : C < C') (hC' : 0 < C')
    (hC : ∀ y : F, ∃ x : E, f x = y ∧ ‖x‖ ≤ C * ‖y‖)
    {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U) :
    {y : F | ((f ⁻¹' {y} ∩ Metric.closedBall 0 (C' * ‖y‖)) ∩ U).Nonempty} ∈ 𝓝 (0 : F) := by
  obtain ⟨ε, hε_pos, hεU⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : F) (div_pos hε_pos hC')) fun y hy => ?_
  rw [mem_ball_zero_iff] at hy
  obtain ⟨x, hfx, hx_norm⟩ := hC y
  have hx_le : ‖x‖ ≤ C' * ‖y‖ := hx_norm.trans (mul_le_mul_of_nonneg_right hCC'.le (norm_nonneg y))
  have hx_lt : ‖x‖ < ε := by
    calc ‖x‖ ≤ C' * ‖y‖ := hx_le
      _ < C' * (ε / C') := mul_lt_mul_of_pos_left hy hC'
      _ = ε := mul_div_cancel₀ ε hC'.ne'
  exact ⟨x, ⟨hfx, mem_closedBall_zero_iff.mpr hx_le⟩,
    hεU (mem_ball_zero_iff.mpr hx_lt)⟩

private lemma preimage_inter_closedBall_mem_nhds_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (hf : IsOpenMap f) {C C' : ℝ} (hCC' : C < C')
    (hC : ∀ y : F, ∃ x : E, f x = y ∧ ‖x‖ ≤ C * ‖y‖)
    {U : Set E} (hU : IsOpen U) {y₀ : F} (hy₀ : y₀ ≠ 0) {x₀ : E}
    (hx₀_eq : f x₀ = y₀) (hx₀_le : ‖x₀‖ ≤ C' * ‖y₀‖) (hx₀_U : x₀ ∈ U) :
    {y : F | ((f ⁻¹' {y} ∩ Metric.closedBall 0 (C' * ‖y‖)) ∩ U).Nonempty} ∈ 𝓝 y₀ := by
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  obtain ⟨x₁, hx₁_eq, hx₁_norm⟩ := hC y₀
  let γ : ℝ → E := fun t => (1 - t) • x₀ + t • x₁
  have hγ_cont : Continuous γ := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (hU.preimage hγ_cont) 0
    (by simpa [γ] using hx₀_U)
  let t : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hx_U : γ t ∈ U := hδ (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  have hx_eq : f (γ t) = y₀ := by
    simp [γ, map_add, map_smul, hx₀_eq, hx₁_eq, ← add_smul]
  have hx_lt : ‖γ t‖ < C' * ‖y₀‖ := by
    have hgap : 0 < t * (C' - C) * ‖y₀‖ := by positivity
    calc ‖γ t‖ ≤ ‖(1 - t) • x₀‖ + ‖t • x₁‖ := norm_add_le _ _
      _ = (1 - t) * ‖x₀‖ + t * ‖x₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt_one.le),
            Real.norm_of_nonneg ht_pos.le]
      _ ≤ (1 - t) * (C' * ‖y₀‖) + t * (C * ‖y₀‖) := by gcongr
      _ = C' * ‖y₀‖ - t * (C' - C) * ‖y₀‖ := by ring
      _ < C' * ‖y₀‖ := sub_lt_self _ hgap
  obtain ⟨r₀, hr₀_pos, hr₀U⟩ := Metric.isOpen_iff.mp hU (γ t) hx_U
  let r : ℝ := min r₀ ((C' * ‖y₀‖ - ‖γ t‖) / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos (sub_pos.mpr hx_lt))
  let V : Set F := (f '' Metric.ball (γ t) r) ∩ {y : F | ‖γ t‖ + r < C' * ‖y‖}
  have hV_open : IsOpen V :=
    (hf _ Metric.isOpen_ball).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_norm))
  have hy₀_V : y₀ ∈ V := ⟨⟨γ t, Metric.mem_ball_self hr_pos, hx_eq⟩, by
    change ‖γ t‖ + r < C' * ‖y₀‖
    linarith [min_le_right r₀ ((C' * ‖y₀‖ - ‖γ t‖) / 2)]⟩
  refine Filter.mem_of_superset (hV_open.mem_nhds hy₀_V) fun y hy => ?_
  obtain ⟨⟨x', hx'_ball, hfx'⟩, hy_norm⟩ := hy
  have hx'_cb : ‖x'‖ ≤ C' * ‖y‖ := by
    have hdist : ‖x' - γ t‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx'_ball
    have htri : ‖x'‖ ≤ ‖γ t‖ + ‖x' - γ t‖ := by
      simpa [sub_add_cancel] using norm_add_le (γ t) (x' - γ t)
    linarith [show ‖γ t‖ + r < C' * ‖y‖ from hy_norm]
  have hx'_U : x' ∈ U := hr₀U (Metric.ball_subset_ball (min_le_left _ _) hx'_ball)
  exact ⟨x', ⟨hfx', mem_closedBall_zero_iff.mpr hx'_cb⟩, hx'_U⟩

private lemma lowerHemicontinuous_preimage_inter_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (hf : IsOpenMap f) {C C' : ℝ} (hC_nonneg : 0 ≤ C) (hCC' : C < C')
    (hC : ∀ y : F, ∃ x : E, f x = y ∧ ‖x‖ ≤ C * ‖y‖) :
    LowerHemicontinuous (fun y : F => f ⁻¹' {y} ∩ Metric.closedBall 0 (C' * ‖y‖)) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro y₀ ⟨x₀, ⟨hx₀_eq, hx₀_cb⟩, hx₀_U⟩
  have hx₀_le : ‖x₀‖ ≤ C' * ‖y₀‖ := mem_closedBall_zero_iff.mp hx₀_cb
  by_cases hy₀ : y₀ = 0
  · subst hy₀
    have hx₀_zero : x₀ = 0 := norm_le_zero_iff.mp (by simpa using hx₀_le)
    exact preimage_inter_closedBall_mem_nhds_zero f hCC' (hC_nonneg.trans_lt hCC') hC hU
      (hx₀_zero ▸ hx₀_U)
  · exact preimage_inter_closedBall_mem_nhds_of_ne_zero f hf hCC' hC hU hy₀ hx₀_eq hx₀_le hx₀_U

private lemma exists_continuous_nonlinearRightInverse_real_of_isOpenMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →L[ℝ] F) (hf : IsOpenMap f) :
    ∃ s : f.NonlinearRightInverse, Continuous s := by
  obtain ⟨C, hC_pos, hC⟩ := exists_preimage_norm_le_of_isOpenMap f hf
  let C' : ℝ := C + 1
  have hCC' : C < C' := lt_add_one C
  have hC'_pos : 0 < C' := by positivity
  let Φ : F → Set E := fun y => f ⁻¹' {y} ∩ Metric.closedBall 0 (C' * ‖y‖)
  have hΦ_lhc : LowerHemicontinuous Φ :=
    lowerHemicontinuous_preimage_inter_closedBall f hf hC_pos.le hCC' hC
  have hΦ_ne : ∀ y : F, (Φ y).Nonempty := fun y => by
    obtain ⟨x, hfx, hx_norm⟩ := hC y
    exact ⟨x, hfx, mem_closedBall_zero_iff.mpr
      (hx_norm.trans (mul_le_mul_of_nonneg_right hCC'.le (norm_nonneg y)))⟩
  have hΦ_conv : ∀ y : F, Convex ℝ (Φ y) := fun y =>
    ((convex_singleton y).linear_preimage f.toLinearMap).inter (convex_closedBall 0 _)
  have hΦ_closed : ∀ y : F, IsClosed (Φ y) := fun y =>
    (isClosed_singleton.preimage f.continuous).inter Metric.isClosed_closedBall
  obtain ⟨s, hs_cont, hs_mem⟩ := hΦ_lhc.exists_continuous_selection hΦ_ne hΦ_conv hΦ_closed
  refine ⟨⟨s, ⟨C', hC'_pos.le⟩, fun y => ?_, fun y => (hs_mem y).1⟩, hs_cont⟩
  exact mem_closedBall_zero_iff.mp (hs_mem y).2

end Real

/-- Given a continuous right inverse `s` to a continuous semilinear map `f : E →SL[σ] F`,
`E` is homeomorphic to `LinearMap.ker (f : E →ₛₗ[σ] F) × F` via
`x ↦ (⟨x - s (f x), _⟩, f x)`. -/
@[expose]
def homeomorphKerProd {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
    {E : Type*} [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSub E]
    {F : Type*} [AddCommGroup F] [Module S F] [TopologicalSpace F]
    (f : E →SL[σ] F) {s : F → E} (hs : Continuous s) (hfs : RightInverse s f) :
    E ≃ₜ LinearMap.ker (f : E →ₛₗ[σ] F) × F where
  toFun x := (⟨x - s (f x), by simp [LinearMap.mem_ker, hfs (f x)]⟩, f x)
  invFun p := (p.1 : E) + s p.2
  left_inv x := by simp
  right_inv p := by
    have hp : f (p.1 : E) = 0 := LinearMap.mem_ker.mp p.1.property
    ext <;> simp [hp, hfs p.2]
  continuous_toFun :=
    (Continuous.subtype_mk (continuous_id.sub (hs.comp f.continuous)) _).prodMk f.continuous
  continuous_invFun := (continuous_subtypeVal.comp continuous_fst).add (hs.comp continuous_snd)

@[simp]
theorem homeomorphKerProd_apply {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
    {E : Type*} [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSub E]
    {F : Type*} [AddCommGroup F] [Module S F] [TopologicalSpace F]
    (f : E →SL[σ] F) {s : F → E} (hs : Continuous s) (hfs : RightInverse s f) (x : E) :
    f.homeomorphKerProd hs hfs x = (⟨x - s (f x), by simp [LinearMap.mem_ker, hfs (f x)]⟩, f x) :=
  rfl

@[simp]
theorem homeomorphKerProd_symm_apply {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
    {E : Type*} [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSub E]
    {F : Type*} [AddCommGroup F] [Module S F] [TopologicalSpace F]
    (f : E →SL[σ] F) {s : F → E} (hs : Continuous s) (hfs : RightInverse s f)
    (p : LinearMap.ker (f : E →ₛₗ[σ] F) × F) :
    (f.homeomorphKerProd hs hfs).symm p = (p.1 : E) + s p.2 :=
  rfl

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Bartle–Graves theorem** (open map version): every open continuous linear map `f : E →L[𝕜] F`
from a Banach space `E` to a normed space `F` over `𝕜` (`ℝ` or `ℂ`) admits a continuous (in
general nonlinear) right inverse `s : f.NonlinearRightInverse`. -/
theorem exists_continuous_nonlinearRightInverse_of_isOpenMap (f : E →L[𝕜] F) (hf : IsOpenMap f) :
    ∃ s : f.NonlinearRightInverse, Continuous s := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  obtain ⟨s, hs⟩ :=
    exists_continuous_nonlinearRightInverse_real_of_isOpenMap (f.restrictScalars ℝ) hf
  exact ⟨⟨s, s.nnNorm, s.bound', s.right_inv'⟩, hs⟩

/-- **Bartle–Graves theorem**: every surjective continuous linear map `f : E →L[𝕜] F` between
Banach spaces over `𝕜` (`ℝ` or `ℂ`) admits a continuous (in general nonlinear) right inverse
`s : f.NonlinearRightInverse`. -/
theorem exists_continuous_nonlinearRightInverse [CompleteSpace F]
    (f : E →L[𝕜] F) (hf : Surjective f) :
    ∃ s : f.NonlinearRightInverse, Continuous s :=
  f.exists_continuous_nonlinearRightInverse_of_isOpenMap (f.isOpenMap hf)

/-- Every open continuous linear map `f : E →L[𝕜] F` from a Banach space `E` to a normed space `F`
over `𝕜` induces a topological splitting `Nonempty (E ≃ₜ LinearMap.ker (f : E →ₗ[𝕜] F) × F)`. -/
theorem nonempty_homeomorph_ker_prod_of_isOpenMap (f : E →L[𝕜] F) (hf : IsOpenMap f) :
    Nonempty (E ≃ₜ LinearMap.ker (f : E →ₗ[𝕜] F) × F) :=
  let ⟨s, hs⟩ := f.exists_continuous_nonlinearRightInverse_of_isOpenMap hf
  ⟨f.homeomorphKerProd hs s.right_inv⟩

/-- Every surjective continuous linear map `f : E →L[𝕜] F` between Banach spaces over `𝕜` induces
a topological splitting `Nonempty (E ≃ₜ LinearMap.ker (f : E →ₗ[𝕜] F) × F)`. -/
theorem nonempty_homeomorph_ker_prod [CompleteSpace F] (f : E →L[𝕜] F) (hf : Surjective f) :
    Nonempty (E ≃ₜ LinearMap.ker (f : E →ₗ[𝕜] F) × F) :=
  f.nonempty_homeomorph_ker_prod_of_isOpenMap (f.isOpenMap hf)

end RCLike

end ContinuousLinearMap

namespace Submodule

/-- **Bartle–Graves topological splitting**: if `Y` is a closed submodule of a real or complex
Banach space `E`, then `E` is homeomorphic to `Y × (E ⧸ Y)`. -/
theorem nonempty_homeomorph_prod_quotient
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (Y : Submodule 𝕜 E) (hY : IsClosed (Y : Set E)) :
    Nonempty (E ≃ₜ Y × (E ⧸ Y)) := by
  have : IsClosed (Y : Set E) := hY
  obtain ⟨e⟩ := ContinuousLinearMap.nonempty_homeomorph_ker_prod_of_isOpenMap
    Y.mkQL Y.isOpenQuotientMap_mkQL.isOpenMap
  have hker : LinearMap.ker (Y.mkQL : E →ₗ[𝕜] E ⧸ Y) = Y := Submodule.ker_mkQ Y
  exact ⟨e.trans ((Homeomorph.setCongr (congrArg SetLike.coe hker)).prodCongr (Homeomorph.refl _))⟩

end Submodule
