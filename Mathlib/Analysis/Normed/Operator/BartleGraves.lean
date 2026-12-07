/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity

/-!
# The Bartle–Graves theorem

This file proves the Bartle–Graves continuous selection theorem for surjective continuous linear
maps between real or complex Banach spaces: every surjective continuous linear map `f : E →L[𝕜] F`
admits a continuous (in general nonlinear) right inverse `s : f.NonlinearRightInverse`, and
consequently `E` is homeomorphic to `f.ker × F`. In particular, for any closed submodule `Y` of a
Banach space `E`, `E ≃ₜ Y × (E ⧸ Y)`.

## Main results

* `ContinuousLinearMap.exists_continuous_nonlinearRightInverse`: every surjective continuous linear
  map between Banach spaces over `𝕜` (`[RCLike 𝕜]`) admits a continuous `NonlinearRightInverse`.
* `ContinuousLinearMap.NonlinearRightInverse.homeomorphKerProd`: any continuous right inverse
  induces a homeomorphism `E ≃ₜ f.ker × F`.
* `ContinuousLinearMap.nonempty_homeomorph_ker_prod`: existence of `E ≃ₜ f.ker × F`
  for every surjective continuous linear map `f : E →L[𝕜] F` between Banach spaces.
* `Submodule.nonempty_homeomorph_prod_quotient`: Bartle–Graves topological splitting
  `Nonempty (E ≃ₜ Y × (E ⧸ Y))` for every closed submodule `Y` of a Banach space `E`.

## References

* R. G. Bartle and L. M. Graves, *Mappings between function spaces*, Trans. Amer. Math. Soc.
  **72** (1952), 400–413.
-/

@[expose] public section

open Function Metric Set Filter Finset Topology

namespace ContinuousLinearMap

section Real

private lemma exists_continuous_nonlinearRightInverse_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E →L[ℝ] F) (hf : Surjective f) :
    ∃ s : f.NonlinearRightInverse, Continuous s := by
  classical
  obtain ⟨C, hC_pos, hlift⟩ := f.exists_preimage_norm_le hf
  let F₀ := { z : F // z ≠ 0 }
  let U : F₀ → Set F₀ := fun w => Metric.ball w ((1 / 4 : ℝ) * ‖w.val‖)
  have hU_open : ∀ w : F₀, IsOpen (U w) := fun _ => Metric.isOpen_ball
  have hU_cov : Set.univ ⊆ ⋃ w : F₀, U w := fun z _ =>
    Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by
      have hz : 0 < ‖z.val‖ := norm_pos_iff.mpr z.property
      positivity)⟩
  obtain ⟨ρ, hρ_sub⟩ :=
    PartitionOfUnity.exists_isSubordinate (X := F₀) isClosed_univ U hU_open hU_cov
  let xw : F₀ → E := fun w => (hlift w.val).choose
  have hxw_eq : ∀ w : F₀, f (xw w) = w.val := fun w => (hlift w.val).choose_spec.left
  have hxw_norm : ∀ w : F₀, ‖xw w‖ ≤ C * ‖w.val‖ := fun w => (hlift w.val).choose_spec.right
  let g₀ : F₀ → E := fun z => ∑ᶠ w : F₀, ρ w z • xw w
  have hg₀_cont : Continuous g₀ := ρ.continuous_finsum_smul fun _ _ _ => continuousAt_const
  let g (z : F) : E := if hz : z = 0 then 0 else g₀ ⟨z, hz⟩
  have hg_zero : g 0 = 0 := by simp [g]
  let M : ℝ := (4 / 3 : ℝ) * C
  have hM_pos : 0 < M := by positivity
  have hg_bounds : ∀ z : F, ‖g z‖ ≤ M * ‖z‖ ∧ ‖f (g z) - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [hg_zero]
    · let z₀ : F₀ := ⟨z, hz⟩
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hsub_pt : ∀ w ∈ ρ.finsupport z₀,
          ‖w.val‖ ≤ (4 / 3 : ℝ) * ‖z‖ ∧ ‖w.val - z‖ ≤ (1 / 3 : ℝ) * ‖z‖ := by
        intro w hw
        have hw_mem : z₀ ∈ tsupport (ρ w) := subset_closure ((ρ.mem_finsupport z₀).mp hw)
        have hw_ball : z₀ ∈ U w := hρ_sub w hw_mem
        rw [Metric.mem_ball] at hw_ball
        have hdist : ‖z - w.val‖ < (1 / 4 : ℝ) * ‖w.val‖ := by
          change dist z₀.val w.val < (1 / 4 : ℝ) * ‖w.val‖ at hw_ball
          rwa [dist_eq_norm] at hw_ball
        have h1 : ‖w.val‖ - ‖z‖ ≤ ‖w.val - z‖ := norm_sub_norm_le w.val z
        rw [norm_sub_rev] at h1
        have hw_le : ‖w.val‖ ≤ (4 / 3 : ℝ) * ‖z‖ := by linarith
        have hdiff_le : ‖w.val - z‖ ≤ (1 / 3 : ℝ) * ‖z‖ := by rw [norm_sub_rev]; linarith
        exact ⟨hw_le, hdiff_le⟩
      have hg_fin : g z = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • xw w := by
        change (if hz' : z = 0 then 0 else g₀ ⟨z, hz'⟩) = _
        split_ifs
        · exact (ρ.sum_finsupport_smul_eq_finsum (fun w _ => xw w)).symm
      have hsum1 : ∑ w ∈ ρ.finsupport z₀, ρ w z₀ = 1 := ρ.sum_finsupport (Set.mem_univ z₀)
      constructor
      · rw [hg_fin]
        calc ‖∑ w ∈ ρ.finsupport z₀, ρ w z₀ • xw w‖
            ≤ ∑ w ∈ ρ.finsupport z₀, ‖ρ w z₀ • xw w‖ := norm_sum_le _ _
          _ = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ * ‖xw w‖ :=
              Finset.sum_congr rfl fun w _ => by
                rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg w z₀)]
          _ ≤ ∑ w ∈ ρ.finsupport z₀, ρ w z₀ * (M * ‖z‖) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hxw_w : ‖xw w‖ ≤ M * ‖z‖ := by
                calc ‖xw w‖ ≤ C * ‖w.val‖ := hxw_norm w
                  _ ≤ C * ((4 / 3 : ℝ) * ‖z‖) := by gcongr; exact (hsub_pt w hw).left
                  _ = M * ‖z‖ := by dsimp [M]; ring
              exact mul_le_mul_of_nonneg_left hxw_w (ρ.nonneg w z₀)
          _ = (∑ w ∈ ρ.finsupport z₀, ρ w z₀) * (M * ‖z‖) := (Finset.sum_mul _ _ _).symm
          _ = M * ‖z‖ := by rw [hsum1, one_mul]
      · rw [hg_fin, map_sum]
        have hf_sub : ∑ w ∈ ρ.finsupport z₀, f (ρ w z₀ • xw w) - z =
            ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • (w.val - z) := by
          have hz_eq : z = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • z := by
            rw [← Finset.sum_smul, hsum1, one_smul]
          calc ∑ w ∈ ρ.finsupport z₀, f (ρ w z₀ • xw w) - z
              = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • w.val -
                  ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • z := by
                  conv_lhs => rhs; rw [hz_eq]
                  congr 1
                  exact Finset.sum_congr rfl fun w _ => by rw [map_smul, hxw_eq w]
            _ = ∑ w ∈ ρ.finsupport z₀, (ρ w z₀ • w.val - ρ w z₀ • z) :=
                  (Finset.sum_sub_distrib (f := fun w => ρ w z₀ • w.val)
                    (g := fun w => ρ w z₀ • z)).symm
            _ = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ • (w.val - z) :=
                  Finset.sum_congr rfl fun w _ => (smul_sub _ _ _).symm
        rw [hf_sub]
        calc ‖∑ w ∈ ρ.finsupport z₀, ρ w z₀ • (w.val - z)‖
            ≤ ∑ w ∈ ρ.finsupport z₀, ‖ρ w z₀ • (w.val - z)‖ := norm_sum_le _ _
          _ = ∑ w ∈ ρ.finsupport z₀, ρ w z₀ * ‖w.val - z‖ :=
              Finset.sum_congr rfl fun w _ => by
                rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg w z₀)]
          _ ≤ ∑ w ∈ ρ.finsupport z₀, ρ w z₀ * ((1 / 2 : ℝ) * ‖z‖) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hle : ‖w.val - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := (hsub_pt w hw).right.trans (by linarith)
              exact mul_le_mul_of_nonneg_left hle (ρ.nonneg w z₀)
          _ = (∑ w ∈ ρ.finsupport z₀, ρ w z₀) * ((1 / 2 : ℝ) * ‖z‖) := (Finset.sum_mul _ _ _).symm
          _ = (1 / 2 : ℝ) * ‖z‖ := by rw [hsum1, one_mul]
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / M, div_pos hε hM_pos, fun {y} hy => ?_⟩
      rw [dist_eq_norm, hg_zero, sub_zero]
      rw [dist_zero_right] at hy
      calc ‖g y‖ ≤ M * ‖y‖ := (hg_bounds y).left
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hy hM_pos
        _ = ε := mul_div_cancel₀ _ hM_pos.ne'
    · have hopen : IsOpen { y : F | y ≠ 0 } := (isClosed_singleton (x := (0 : F))).isOpen_compl
      let U₀ : Set F := { y : F | y ≠ 0 }
      have hgU : ContinuousOn g U₀ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : U₀.domRestrict g = g₀ ∘ fun y : U₀ => (⟨y.val, y.property⟩ : F₀) := by
          ext y
          change (if hy' : y.val = 0 then 0 else g₀ ⟨y.val, hy'⟩) = g₀ ⟨y.val, y.property⟩
          split_ifs with h
          · exact absurd h y.property
          · rfl
        rw [heq]
        exact hg₀_cont.comp (Continuous.subtype_mk continuous_subtypeVal _)
      exact hgU.continuousAt (hopen.mem_nhds hz)
  let step_r (w : F) : F := w - f (g w)
  have hstep_cont : Continuous step_r := continuous_id.sub (f.continuous.comp hg_cont)
  let r (n : ℕ) (z : F) : F := step_r^[n] z
  have hr_cont : ∀ n : ℕ, Continuous (r n) := fun n => hstep_cont.iterate n
  have hr_norm : ∀ n z, ‖r n z‖ ≤ (1 / 2 : ℝ) ^ n * ‖z‖ := fun n z => by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      have hsucc : r (n + 1) z = r n z - f (g (r n z)) := Function.iterate_succ_apply' step_r n z
      calc ‖r (n + 1) z‖
          = ‖f (g (r n z)) - r n z‖ := by rw [hsucc, norm_sub_rev]
        _ ≤ (1 / 2 : ℝ) * ‖r n z‖ := (hg_bounds (r n z)).right
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * ‖z‖) := by gcongr
        _ = (1 / 2 : ℝ) ^ (n + 1) * ‖z‖ := by ring
  let s (z : F) : E := ∑' n : ℕ, g (r n z)
  have hs_norm_le : ∀ z (n : ℕ), ‖g (r n z)‖ ≤ (M * ‖z‖) * (1 / 2 : ℝ) ^ n := fun z n => by
    calc ‖g (r n z)‖ ≤ M * ‖r n z‖ := (hg_bounds _).left
      _ ≤ M * ((1 / 2 : ℝ) ^ n * ‖z‖) := by gcongr; exact hr_norm n z
      _ = (M * ‖z‖) * (1 / 2 : ℝ) ^ n := by ring
  have hs_norm_sum : ∀ z : F, Summable (fun n => ‖g (r n z)‖) := fun z =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hs_norm_le z)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hs_summable : ∀ z : F, Summable (fun n => g (r n z)) := fun z => (hs_norm_sum z).of_norm
  have hs_bound : ∀ z : F, ‖s z‖ ≤ (2 * M) * ‖z‖ := fun z => by
    have hnorm_sum : Summable (fun n : ℕ => (M * ‖z‖) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ‖s z‖ ≤ ∑' n : ℕ, ‖g (r n z)‖ := norm_tsum_le_tsum_norm (hs_norm_sum z)
      _ ≤ ∑' n : ℕ, (M * ‖z‖) * (1 / 2 : ℝ) ^ n :=
          (hs_norm_sum z).tsum_le_tsum (hs_norm_le z) hnorm_sum
      _ = (M * ‖z‖) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
      _ = (M * ‖z‖) * 2 := by rw [tsum_geometric_two]
      _ = (2 * M) * ‖z‖ := by ring
  have hs_cont : Continuous s := by
    rw [continuous_iff_continuousAt]
    intro z
    let R := ‖z‖ + 1
    let B := Metric.ball z 1
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hcontOn : ContinuousOn s B := by
      refine continuousOn_tsum (u := fun n => (M * R) * (1 / 2 : ℝ) ^ n)
        (fun n => (hg_cont.comp (hr_cont n)).continuousOn) ?_ (fun n y hy => ?_)
      · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      · have hy_norm : ‖y‖ ≤ R := by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have := norm_le_norm_sub_add y z
          linarith
        calc ‖g (r n y)‖ ≤ M * ‖r n y‖ := (hg_bounds _).left
          _ ≤ M * ((1 / 2 : ℝ) ^ n * ‖y‖) := by gcongr; exact hr_norm n y
          _ ≤ M * ((1 / 2 : ℝ) ^ n * R) := by gcongr
          _ = (M * R) * (1 / 2 : ℝ) ^ n := by ring
    exact hcontOn.continuousAt (hB_open.mem_nhds (Metric.mem_ball_self one_pos))
  have hs_sec : ∀ z : F, f (s z) = z := fun z => by
    have hpart : ∀ N : ℕ, f (∑ n ∈ Finset.range N, g (r n z)) = z - r N z := fun N => by
      rw [map_sum]
      induction N with
      | zero => simp [r]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hr_step : r (n + 1) z = r n z - f (g (r n z)) :=
          Function.iterate_succ_apply' step_r n z
        rw [hr_step]; abel
    have hL₁ : Filter.Tendsto (fun N => f (∑ n ∈ Finset.range N, g (r n z)))
        Filter.atTop (nhds (f (s z))) :=
      (f.continuous.tendsto _).comp (hs_summable z).hasSum.tendsto_sum_nat
    have hL₂ : Filter.Tendsto (fun N => z - r N z) Filter.atTop (nhds z) := by
      have hr0 : Filter.Tendsto (fun N => r N z) Filter.atTop (nhds (0 : F)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim0 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖z‖)
            Filter.atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 : ℝ) / 2 < 1)).mul_const ‖z‖
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
          (fun _ => norm_nonneg _) (fun n => hr_norm n z)
      simpa using tendsto_const_nhds.sub hr0
    exact tendsto_nhds_unique (hL₁.congr hpart) hL₂
  exact ⟨⟨s, ⟨2 * M, by positivity⟩, hs_bound, hs_sec⟩, hs_cont⟩

end Real

/-- Given a continuous nonlinear right inverse `s` to a continuous linear map `f : E →L[𝕜] F`,
`E` is homeomorphic to `LinearMap.ker (f : E →ₗ[𝕜] F) × F` via
`x ↦ (⟨x - s (f x), _⟩, f x)`. -/
def NonlinearRightInverse.homeomorphKerProd
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E →L[𝕜] F} (s : f.NonlinearRightInverse) (hs : Continuous s) :
    E ≃ₜ LinearMap.ker (f : E →ₗ[𝕜] F) × F where
  toFun x := (⟨x - s (f x), by simp [LinearMap.mem_ker]⟩, f x)
  invFun p := (p.1 : E) + s p.2
  left_inv x := by simp
  right_inv p := by
    have hp : f (p.1 : E) = 0 := LinearMap.mem_ker.mp p.1.property
    ext <;> simp [hp]
  continuous_toFun :=
    (Continuous.subtype_mk (continuous_id.sub (hs.comp f.continuous)) _).prodMk f.continuous
  continuous_invFun := (continuous_subtypeVal.comp continuous_fst).add (hs.comp continuous_snd)

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Bartle–Graves theorem**: every surjective continuous linear map `f : E →L[𝕜] F` between
Banach spaces over `𝕜` (`ℝ` or `ℂ`) admits a continuous (in general nonlinear) right inverse
`s : f.NonlinearRightInverse`. -/
theorem exists_continuous_nonlinearRightInverse (f : E →L[𝕜] F) (hf : Surjective f) :
    ∃ s : f.NonlinearRightInverse, Continuous s := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  obtain ⟨s, hs⟩ := exists_continuous_nonlinearRightInverse_real (f.restrictScalars ℝ) hf
  exact ⟨⟨s, s.nnNorm, s.bound', s.right_inv'⟩, hs⟩

/-- Every surjective continuous linear map `f : E →L[𝕜] F` between Banach spaces over `𝕜` induces
a topological splitting `Nonempty (E ≃ₜ LinearMap.ker (f : E →ₗ[𝕜] F) × F)`. -/
theorem nonempty_homeomorph_ker_prod (f : E →L[𝕜] F) (hf : Surjective f) :
    Nonempty (E ≃ₜ LinearMap.ker (f : E →ₗ[𝕜] F) × F) :=
  let ⟨s, hs⟩ := exists_continuous_nonlinearRightInverse f hf
  ⟨NonlinearRightInverse.homeomorphKerProd s hs⟩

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
  let q : E →L[𝕜] E ⧸ Y :=
    Y.mkQ.mkContinuous 1 fun m => by simpa using Submodule.Quotient.norm_mk_le Y m
  obtain ⟨e⟩ := ContinuousLinearMap.nonempty_homeomorph_ker_prod q Y.mkQ_surjective
  have hker : LinearMap.ker (q : E →ₗ[𝕜] E ⧸ Y) = Y := Submodule.ker_mkQ Y
  exact ⟨e.trans ((Homeomorph.setCongr (congrArg SetLike.coe hker)).prodCongr (Homeomorph.refl _))⟩

end Submodule
