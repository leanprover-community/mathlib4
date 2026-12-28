/-
Copyright (c) 2019 Jan-David Salchow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jan-David Salchow, Sébastien Gouëzel, Jean Lo
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Operator norm as an `NNNorm`

Operator norm as an `NNNorm`, i.e. taking values in non-negative reals.
-/

public section

suppress_compilation

open Filter hiding map_smul
open scoped NNReal Topology Uniformity ENNReal
open Metric ContinuousLinearMap
open Set Real

variable {𝕜 𝕜₂ 𝕜₃ E F G : Type*}

section NontriviallySemiNormed

variable [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] [NormedSpace 𝕜₃ G]
variable {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜 →+* 𝕜₃} [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
variable [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₃] [RingHomIsometric σ₁₃]

namespace ContinuousLinearMap

theorem nnNorm_def (f : E →SL[σ₁₂] F) : ‖f‖₊ = sInf { c | ∀ x, ‖f x‖₊ ≤ c * ‖x‖₊ } := by
  ext
  rw [NNReal.coe_sInf, coe_nnNorm, norm_def, NNReal.coe_image]
  simp_rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, mem_ofPred_eq, NNReal.coe_mk,
    exists_prop]

@[deprecated (since := "2026-10-31")] alias nnnorm_def := nnNorm_def

@[simp, nontriviality]
theorem opNNNorm_subsingleton [Subsingleton E] (f : E →SL[σ₁₂] F) : ‖f‖₊ = 0 :=
  NNReal.eq f.opNorm_subsingleton

@[simp, nontriviality]
theorem opENorm_subsingleton [Subsingleton E] (f : E →SL[σ₁₂] F) : ‖f‖ₑ = 0 := by
  simpa only [eNorm_eq_nnNorm, ENNReal.coe_zero] using congr(($(f.opNNNorm_subsingleton) : ℝ≥0∞))

/-- If one controls the norm of every `A x`, then one controls the norm of `A`. -/
theorem opNNNorm_le_bound (f : E →SL[σ₁₂] F) (M : ℝ≥0) (hM : ∀ x, ‖f x‖₊ ≤ M * ‖x‖₊) : ‖f‖₊ ≤ M :=
  opNorm_le_bound f (zero_le (a := M)) hM

/-- If one controls the norm of every `A x`, `‖x‖₊ ≠ 0`, then one controls the norm of `A`. -/
theorem opNNNorm_le_bound' (f : E →SL[σ₁₂] F) (M : ℝ≥0) (hM : ∀ x, ‖x‖₊ ≠ 0 → ‖f x‖₊ ≤ M * ‖x‖₊) :
    ‖f‖₊ ≤ M :=
  opNorm_le_bound' f (zero_le (a := M)) fun x hx => hM x <| by rwa [← NNReal.coe_ne_zero]

/-- For a continuous real linear map `f`, if one controls the norm of every `f x`, `‖x‖₊ = 1`, then
one controls the norm of `f`. -/
theorem opNNNorm_le_of_unit_nnNorm [NormedAlgebra ℝ 𝕜] {f : E →SL[σ₁₂] F} {C : ℝ≥0}
    (hf : ∀ x, ‖x‖₊ = 1 → ‖f x‖₊ ≤ C) : ‖f‖₊ ≤ C :=
  opNorm_le_of_unit_norm C.coe_nonneg fun x hx => hf x <| by rwa [← NNReal.coe_eq_one]

@[deprecated (since := "2026-10-31")] alias opNNNorm_le_of_unit_nnnorm := opNNNorm_le_of_unit_nnNorm

theorem opNNNorm_le_of_lipschitzWith {f : E →SL[σ₁₂] F} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ‖f‖₊ ≤ K :=
  opNorm_le_of_lipschitzWith hf

@[deprecated (since := "2026-09-27")]
alias opNNNorm_le_of_lipschitz := opNNNorm_le_of_lipschitzWith

theorem opNNNorm_eq_of_bounds {φ : E →SL[σ₁₂] F} (M : ℝ≥0) (h_above : ∀ x, ‖φ x‖₊ ≤ M * ‖x‖₊)
    (h_below : ∀ N, (∀ x, ‖φ x‖₊ ≤ N * ‖x‖₊) → M ≤ N) : ‖φ‖₊ = M :=
  Nonneg.ext <| opNorm_eq_of_bounds (zero_le (a := M)) h_above fun N hN h ↦ h_below ⟨N, hN⟩ h

theorem opNNNorm_le_iff {f : E →SL[σ₁₂] F} {C : ℝ≥0} : ‖f‖₊ ≤ C ↔ ∀ x, ‖f x‖₊ ≤ C * ‖x‖₊ :=
  opNorm_le_iff C.val_nonneg

theorem isLeast_opNNNorm (f : E →SL[σ₁₂] F) : IsLeast {C : ℝ≥0 | ∀ x, ‖f x‖₊ ≤ C * ‖x‖₊} ‖f‖₊ := by
  simpa only [← opNNNorm_le_iff] using! isLeast_Ici

theorem opNNNorm_comp_le (h : F →SL[σ₂₃] G) (f : E →SL[σ₁₂] F) : ‖h.comp f‖₊ ≤ ‖h‖₊ * ‖f‖₊ :=
  opNorm_comp_le h f

lemma opENorm_comp_le (h : F →SL[σ₂₃] G) (f : E →SL[σ₁₂] F) : ‖h.comp f‖ₑ ≤ ‖h‖ₑ * ‖f‖ₑ := by
  simpa [eNorm, ← ENNReal.coe_mul] using opNNNorm_comp_le h f

theorem le_opNNNorm (f : E →SL[σ₁₂] F) (x : E) : ‖f x‖₊ ≤ ‖f‖₊ * ‖x‖₊ :=
  f.le_opNorm x

lemma le_opENorm (f : E →SL[σ₁₂] F) (x : E) : ‖f x‖ₑ ≤ ‖f‖ₑ * ‖x‖ₑ := by
  dsimp [eNorm]; exact mod_cast le_opNNNorm ..

@[deprecated (since := "2026-06-27")] alias le_opNorm_enorm := le_opENorm

/-- If one controls the eNorm of every `f x`, then one controls the eNorm of `f`. -/
theorem opENorm_le_bound (f : E →SL[σ₁₂] F) {M : ℝ≥0∞} (hM : ∀ x, ‖f x‖ₑ ≤ M * ‖x‖ₑ) :
    ‖f‖ₑ ≤ M := by
  rcases eq_top_or_lt_top M with rfl | h'M
  · simp
  lift M to NNReal using h'M.ne
  simp only [← ofReal_norm, ENNReal.ofReal_le_coe]
  apply opNorm_le_bound _ (by positivity) (fun x ↦ ?_)
  specialize hM x
  simp only [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal] at hM
  rwa [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hM

theorem le_of_opENorm_le_of_le (f : E →SL[σ₁₂] F) {x} {a b : ℝ≥0∞} (hf : ‖f‖ₑ ≤ a) (hx : ‖x‖ₑ ≤ b) :
    ‖f x‖ₑ ≤ a * b :=
  (f.le_opENorm x).trans <| by gcongr

theorem le_opENorm_of_le (f : E →SL[σ₁₂] F) {c : ℝ≥0∞} {x} (h : ‖x‖ₑ ≤ c) : ‖f x‖ₑ ≤ ‖f‖ₑ * c :=
  f.le_of_opENorm_le_of_le le_rfl h

theorem le_of_opENorm_le (f : E →SL[σ₁₂] F) {c : ℝ≥0∞} (h : ‖f‖ₑ ≤ c) (x : E) : ‖f x‖ₑ ≤ c * ‖x‖ₑ :=
  f.le_of_opENorm_le_of_le h le_rfl

theorem opENorm_le_iff {f : E →SL[σ₁₂] F} {M : ℝ≥0∞} :
    ‖f‖ₑ ≤ M ↔ ∀ x, ‖f x‖ₑ ≤ M * ‖x‖ₑ :=
  ⟨f.le_of_opENorm_le, opENorm_le_bound f⟩

theorem nnDist_le_opNNNorm (f : E →SL[σ₁₂] F) (x y : E) : nnDist (f x) (f y) ≤ ‖f‖₊ * nnDist x y :=
  dist_le_opNorm f x y

@[deprecated (since := "2026-11-07")] alias nndist_le_opNNNorm := nnDist_le_opNNNorm

/-- continuous linear maps are Lipschitz continuous. -/
theorem lipschitzWith (f : E →SL[σ₁₂] F) : LipschitzWith ‖f‖₊ f :=
  AddMonoidHomClass.lipschitz_of_bound_nnNorm f _ f.le_opNNNorm

/-- continuous linear maps are Lipschitz continuous. -/
@[deprecated (since := "2026-08-16")] alias lipschitz := lipschitzWith

/-- Evaluation of a continuous linear map `f` at a point is Lipschitz continuous in `f`. -/
theorem lipschitzWith_apply (x : E) : LipschitzWith ‖x‖₊ fun f : E →SL[σ₁₂] F => f x :=
  lipschitzWith_iff_norm_sub_le.2 fun f g => ((f - g).le_opNorm x).trans_eq (mul_comm _ _)

/-- Evaluation of a continuous linear map `f` at a point is Lipschitz continuous in `f`. -/
@[deprecated (since := "2026-08-16")] alias lipschitz_apply := lipschitzWith_apply

theorem exists_mul_lt_apply_of_lt_opNNNorm (f : E →SL[σ₁₂] F) {r : ℝ≥0} (hr : r < ‖f‖₊) :
    ∃ x, r * ‖x‖₊ < ‖f x‖₊ := by
  simpa only [not_forall, not_le, Set.mem_ofPred] using
    notMem_of_lt_csInf (nnNorm_def f ▸ hr : r < sInf { c : ℝ≥0 | ∀ x, ‖f x‖₊ ≤ c * ‖x‖₊ })
      (OrderBot.bddBelow _)

theorem exists_mul_lt_of_lt_opNorm (f : E →SL[σ₁₂] F) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ‖f‖) :
    ∃ x, r * ‖x‖ < ‖f x‖ := by
  lift r to ℝ≥0 using hr₀
  exact f.exists_mul_lt_apply_of_lt_opNNNorm hr

end ContinuousLinearMap

namespace ContinuousLinearEquiv
variable {σ₂₁ : 𝕜₂ →+* 𝕜} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]

protected theorem lipschitzWith (e : E ≃SL[σ₁₂] F) : LipschitzWith ‖(e : E →SL[σ₁₂] F)‖₊ e :=
  (e : E →SL[σ₁₂] F).lipschitzWith

@[deprecated (since := "2026-08-16")] alias lipschitz := lipschitzWith

end ContinuousLinearEquiv

section Antilipschitz

/-- A continuous linear map sufficiently close to an antilipschitz one is antilipschitz. -/
theorem AntilipschitzWith.of_nnNorm_sub_lt {f g : E →SL[σ₁₂] F} {K : ℝ≥0}
    (hf : AntilipschitzWith K f) (hfg : ‖g - f‖₊ < K⁻¹) :
    AntilipschitzWith (K⁻¹ - ‖g - f‖₊)⁻¹ g :=
  hf.add_sub_lipschitzWith (g - f).lipschitzWith hfg

/-- If a continuous linear map `f` is antilipschitz with constant `K`, then for every `K' > K` all
continuous linear maps in a neighbourhood of `f` are antilipschitz with constant `K'`. -/
theorem AntilipschitzWith.eventually_nhds {f : E →SL[σ₁₂] F} {K K' : ℝ≥0} (hK : K < K')
    (hf : AntilipschitzWith K f) : ∀ᶠ g : E →SL[σ₁₂] F in 𝓝 f, AntilipschitzWith K' g := by
  obtain ⟨L, hKL, hLK'⟩ := exists_between hK
  have hL : 0 < L := hKL.pos
  have hr : 0 < L⁻¹ - K'⁻¹ := tsub_pos_of_lt ((inv_lt_inv₀ (hL.trans hLK') hL).2 hLK')
  filter_upwards [ball_mem_nhds f (NNReal.coe_pos.2 hr)] with g hg
  have hg : ‖g - f‖₊ < L⁻¹ - K'⁻¹ := mem_ball_iff_norm.1 hg
  exact ((hf.mono hKL.le).of_nnNorm_sub_lt (hg.trans_le tsub_le_self)).mono <|
    inv_le_of_inv_le₀ (hL.trans hLK') (le_tsub_of_add_le_right (lt_tsub_iff_left.1 hg).le)

/-- If all maps in a compact set `S` of continuous linear maps are antilipschitz, then all maps in
a neighbourhood of `S` are antilipschitz with a common constant. -/
theorem IsCompact.exists_eventually_nhdsSet_antilipschitzWith {S : Set (E →SL[σ₁₂] F)}
    (hS : IsCompact S) (h : ∀ f ∈ S, ∃ K, AntilipschitzWith K f) :
    ∃ K, ∀ᶠ g : E →SL[σ₁₂] F in 𝓝ˢ S, AntilipschitzWith K g := by
  have hmono : Monotone fun K : ℝ≥0 ↦ interior {g : E →SL[σ₁₂] F | AntilipschitzWith K g} :=
    fun _ _ hK ↦ interior_mono fun _ hg ↦ hg.mono hK
  have hcover : S ⊆ ⋃ K : ℝ≥0, interior {g : E →SL[σ₁₂] F | AntilipschitzWith K g} := by
    intro f hf
    obtain ⟨K, hK⟩ := h f hf
    exact mem_iUnion.2 ⟨K + 1, mem_interior_iff_mem_nhds.2 (hK.eventually_nhds (lt_add_one K))⟩
  obtain ⟨K, hK⟩ := hS.elim_directed_cover _ (fun _ ↦ isOpen_interior) hcover hmono.directed_le
  exact ⟨K, subset_interior_iff_mem_nhdsSet.1 hK⟩

variable {X : Type*} [TopologicalSpace X] {s : Set X} {A : X → E →SL[σ₁₂] F}

/-- If each member of a continuous family of continuous linear maps over a compact set is
antilipschitz, then they are all antilipschitz with a common constant. -/
theorem IsCompact.exists_antilipschitzWith (hs : IsCompact s) (hA : ContinuousOn A s)
    (h : ∀ x ∈ s, ∃ K, AntilipschitzWith K (A x)) :
    ∃ K, ∀ x ∈ s, AntilipschitzWith K (A x) :=
  let ⟨K, hK⟩ := (hs.image_of_continuousOn hA).exists_eventually_nhdsSet_antilipschitzWith
    (forall_mem_image.2 h)
  ⟨K, fun _ hx ↦ hK.self_of_nhdsSet _ (mem_image_of_mem A hx)⟩

/-- If each member of a continuous family of continuous linear maps over a compact set is
antilipschitz, then all maps uniformly close to the family are antilipschitz with a common
constant. -/
theorem IsCompact.exists_antilipschitzWith_of_norm_sub_lt (hs : IsCompact s)
    (hA : ContinuousOn A s) (h : ∀ x ∈ s, ∃ K, AntilipschitzWith K (A x)) :
    ∃ ε > 0, ∃ K, ∀ x ∈ s, ∀ g : E →SL[σ₁₂] F, ‖g - A x‖ < ε → AntilipschitzWith K g := by
  have hc := hs.image_of_continuousOn hA
  obtain ⟨K, hK⟩ := hc.exists_eventually_nhdsSet_antilipschitzWith (forall_mem_image.2 h)
  obtain ⟨ε, hε, H⟩ := (hasBasis_nhdsSet_thickening hc).mem_iff.1 hK
  exact ⟨ε, hε, K, fun x hx g hg ↦
    H (mem_thickening_iff.2 ⟨A x, mem_image_of_mem A hx, by rwa [dist_eq_norm]⟩)⟩

end Antilipschitz

end NontriviallySemiNormed

section DenselyNormedDomain
variable [NormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [DenselyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] {σ₁₂ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ₁₂]

namespace ContinuousLinearMap

theorem exists_lt_apply_of_lt_opNNNorm (f : E →SL[σ₁₂] F) {r : ℝ≥0}
    (hr : r < ‖f‖₊) : ∃ x : E, ‖x‖₊ < 1 ∧ r < ‖f x‖₊ := by
  obtain ⟨y, hy⟩ := f.exists_mul_lt_apply_of_lt_opNNNorm hr
  have hy' : ‖y‖₊ ≠ 0 :=
    nnNorm_ne_zero_iff.2 fun heq => by
      simp [heq, nnNorm_zero, map_zero] at hy
  have hfy : ‖f y‖₊ ≠ 0 := hy.ne_zero
  rw [← inv_inv ‖f y‖₊, NNReal.lt_inv_iff_mul_lt (inv_ne_zero hfy), mul_assoc, mul_comm ‖y‖₊, ←
    mul_assoc, ← NNReal.lt_inv_iff_mul_lt hy'] at hy
  obtain ⟨k, hk₁, hk₂⟩ := NormedField.exists_lt_nnNorm_lt 𝕜 hy
  refine ⟨k • y, (nnNorm_smul k y).symm ▸ (NNReal.lt_inv_iff_mul_lt hy').1 hk₂, ?_⟩
  rwa [map_smulₛₗ f, nnNorm_smul, ← div_lt_iff₀ hfy.bot_lt, div_eq_mul_inv,
    RingHomIsometric.nnNorm_map]

theorem exists_lt_apply_of_lt_opNorm (f : E →SL[σ₁₂] F) {r : ℝ}
    (hr : r < ‖f‖) : ∃ x : E, ‖x‖ < 1 ∧ r < ‖f x‖ := by
  by_cases hr₀ : r < 0
  · exact ⟨0, by simpa using hr₀⟩
  · lift r to ℝ≥0 using not_lt.1 hr₀
    exact f.exists_lt_apply_of_lt_opNNNorm hr

theorem sSup_unit_ball_eq_nnNorm (f : E →SL[σ₁₂] F) :
    sSup ((fun x => ‖f x‖₊) '' ball 0 1) = ‖f‖₊ := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ((nonempty_ball.mpr zero_lt_one).image _) ?_
    fun ub hub => ?_
  · rintro - ⟨x, hx, rfl⟩
    simpa only [mul_one] using! f.le_opNorm_of_le (mem_ball_zero_iff.1 hx).le
  · obtain ⟨x, hx, hxf⟩ := f.exists_lt_apply_of_lt_opNNNorm hub
    exact ⟨_, ⟨x, mem_ball_zero_iff.2 hx, rfl⟩, hxf⟩

@[deprecated (since := "2026-10-31")] alias sSup_unit_ball_eq_nnnorm := sSup_unit_ball_eq_nnNorm

theorem sSup_unit_ball_eq_norm (f : E →SL[σ₁₂] F) :
    sSup ((fun x => ‖f x‖) '' ball 0 1) = ‖f‖ := by
  simpa only [NNReal.coe_sSup, Set.image_image] using! NNReal.coe_inj.2 f.sSup_unit_ball_eq_nnNorm

theorem sSup_unitClosedBall_eq_nnNorm (f : E →SL[σ₁₂] F) :
    sSup ((fun x => ‖f x‖₊) '' closedBall 0 1) = ‖f‖₊ := by
  have hbdd : ∀ y ∈ (fun x => ‖f x‖₊) '' closedBall 0 1, y ≤ ‖f‖₊ := by
    rintro - ⟨x, hx, rfl⟩
    exact f.unit_le_opNorm x (mem_closedBall_zero_iff.1 hx)
  refine le_antisymm (csSup_le ((nonempty_closedBall.mpr zero_le_one).image _) hbdd) ?_
  rw [← sSup_unit_ball_eq_nnNorm]
  gcongr
  exacts [⟨‖f‖₊, hbdd⟩, ball_subset_closedBall]

@[deprecated (since := "2026-10-31")]
alias sSup_unitClosedBall_eq_nnnorm := sSup_unitClosedBall_eq_nnNorm

theorem sSup_unitClosedBall_eq_norm (f : E →SL[σ₁₂] F) :
    sSup ((fun x => ‖f x‖) '' closedBall 0 1) = ‖f‖ := by
  simpa only [NNReal.coe_sSup, Set.image_image] using!
    NNReal.coe_inj.2 f.sSup_unitClosedBall_eq_nnNorm

theorem exists_nnNorm_eq_one_lt_apply_of_lt_opNNNorm [NormedAlgebra ℝ 𝕜]
    (f : E →SL[σ₁₂] F) {r : ℝ≥0} (hr : r < ‖f‖₊) :
    ∃ x : E, ‖x‖₊ = 1 ∧ r < ‖f x‖₊ := by
  obtain ⟨x, hlt, hr⟩ := exists_lt_apply_of_lt_opNNNorm f hr
  obtain rfl | hx0 := eq_zero_or_nnNorm_pos x
  · simp at hr
  use algebraMap ℝ 𝕜 ‖x‖⁻¹ • x
  suffices r < ‖x‖₊⁻¹ * ‖f x‖₊ by simpa [nnNorm_smul, inv_mul_cancel₀ hx0.ne'] using this
  calc
    r < 1⁻¹ * ‖f x‖₊ := by simpa
    _ < ‖x‖₊⁻¹ * ‖f x‖₊ := by gcongr; exact hr.pos

@[deprecated (since := "2026-10-31")]
alias exists_nnnorm_eq_one_lt_apply_of_lt_opNNNorm := exists_nnNorm_eq_one_lt_apply_of_lt_opNNNorm

/-- When the domain is a real normed space, `ContinuousLinearMap.sSup_unitClosedBall_eq_nnNorm` can
be tightened to take the supremum over only the `Metric.sphere`. -/
theorem sSup_sphere_eq_nnNorm [NormedAlgebra ℝ 𝕜] (f : E →SL[σ₁₂] F) :
    sSup ((fun x => ‖f x‖₊) '' Metric.sphere 0 1) = ‖f‖₊ := by
  cases subsingleton_or_nontrivial E
  · simp [sphere_eq_empty_of_subsingleton one_ne_zero]
  have : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ((NormedSpace.sphere_nonempty.mpr zero_le_one).image _) ?_ fun ub hub => ?_
  · rintro - ⟨x, hx, rfl⟩
    simpa only [mul_one] using! f.le_opNorm_of_le (mem_sphere_zero_iff_norm.1 hx).le
  · obtain ⟨x, hx, hxf⟩ := f.exists_nnNorm_eq_one_lt_apply_of_lt_opNNNorm hub
    exact ⟨_, ⟨x, by simpa using! congrArg NNReal.toReal hx, rfl⟩, hxf⟩

@[deprecated (since := "2026-10-31")] alias sSup_sphere_eq_nnnorm := sSup_sphere_eq_nnNorm

/-- When the domain is a real normed space, `ContinuousLinearMap.sSup_unitClosedBall_eq_norm` can be
tightened to take the supremum over only the `Metric.sphere`. -/
theorem sSup_sphere_eq_norm [NormedAlgebra ℝ 𝕜] (f : E →SL[σ₁₂] F) :
    sSup ((fun x => ‖f x‖) '' Metric.sphere 0 1) = ‖f‖ := by
  simpa only [NNReal.coe_sSup, Set.image_image] using! NNReal.coe_inj.2 f.sSup_sphere_eq_nnNorm

end ContinuousLinearMap

end DenselyNormedDomain
