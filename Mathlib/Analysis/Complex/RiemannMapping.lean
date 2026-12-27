/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.UnitDisc.Manifold
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Homotopy.Lifting

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hurwitz
import Mathlib.Analysis.Complex.InjOn
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Riemann mapping theorem

This file contains a proof of the *Riemann mapping theorem*:
if `U` is an open simply connected domain in `ℂ`, and it is not the whole plane,
then it is biholomorphically equivalent to the unit disc.

## Main results

* `Complex.exists_bijOn_unitBall_map_eq_zero`: there exists a function `f : ℂ → ℂ`
  that is analytic on `U` and maps it bijectively onto the unit disc.
* `Complex.exists_diffeomorph_unitDisc_map_eq_zero`: a version for `U : Opens ℂ`
  that gives an analytic diffeomorphism between `U` and `Complex.UnitDisc`.
-/

open Set Metric Function Filter TopologicalSpace
open scoped ContDiff Manifold MatrixGroups Pointwise Topology Uniformity

namespace Complex

/-- Proof of the Riemann Mapping Theorem, step 1.

If `U` is an open simply connected subset of `ℂ` that is not the whole `ℂ`,
then there exists a function `f : ℂ → ℂ` such that

* `f` is injective;
* the image `f '' U` isn't dense in `ℂ`;
* `f` is complex differentiable on `U` with nonzero derivative.

E.g., one can choose `a ∉ U`, then take `f z` to be the square root of `z - a`.
-/
theorem exists_injective_not_dense_image_deriv_ne_zero {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) :
    ∃ f : ℂ → ℂ, Injective f ∧ ¬Dense (f '' U) ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  -- WLOG, `0 ∉ U`, otherwise we choose `a ∉ U` and replace `U` with `-a +ᵥ U`
  wlog hU₀ : 0 ∉ U
  · rw [ne_univ_iff_exists_notMem] at hU
    rcases hU with ⟨a, ha⟩
    specialize this (hUo.vadd (-a)) (by simpa) (by simp [hU])
      (by simpa [mem_vadd_set_iff_neg_vadd_mem])
    rcases this with ⟨f, hf_inj, hf_dense, hdf⟩
    refine ⟨f ∘ (-a + ·), hf_inj.comp (add_right_injective (-a)), ?_, fun z hz ↦ ?_⟩
    · simpa only [← image_vadd, Set.image_image] using! hf_dense
    · simpa [Function.comp_def, deriv_comp_const_add] using hdf (-a + z) (mapsTo_image _ _ hz)
  -- Choose a continuous branch of `√z` on `U`.
  -- This is the function we're looking for.
  rcases exists_continuousOn_pow_eq hUc hUo continuousOn_id (by rwa [image_id]) two_ne_zero
    with ⟨f, hfc, hf_inv⟩
  replace hf_inv : LeftInverse (· ^ 2) f := hf_inv
  -- Then `0 ∉ f '' U`
  have hf₀ : ∀ z ∈ U, f z ≠ 0 := by
    intro z hz hfz
    simpa [hfz, (ne_of_mem_of_not_mem hz hU₀).symm] using hf_inv z
  -- Note that `f` is strictly differentiable at every point of `U`
  -- with derivative `1 / (2 * f z)`.
  have hdf : ∀ z ∈ U, HasStrictDerivAt f (2 * f z)⁻¹ z := by
    intro z hz
    apply HasStrictDerivAt.of_local_left_inverse
    · exact hfc.continuousAt <| hUo.mem_nhds hz
    · simpa using hasStrictDerivAt_pow 2 (f z)
    · simpa using hf₀ z hz
    · exact .of_forall hf_inv
  -- `f` has a left inverse, so it's injective. Let's show that `f '' U` isn't dense in `ℂ`.
  refine ⟨f, hf_inv.injective, ?_, fun z hz ↦ ?_⟩
  · -- Take a point `x ∈ U`.
    simp only [Dense, not_forall, mem_closure_iff_frequently, not_frequently]
    rcases hUc.nonempty with ⟨x, hx⟩
    -- Show that `-f x` has a neighborhood disjoint with `f '' U`.
    use -f x
    -- Since `f` is strictly differentiable at `x` with nonzero derivative,
    -- `f '' U` is a neighborhood of `f x`.
    have : f '' U ∈ 𝓝 (f x) := by
      rw [← (hdf x hx).map_nhds_eq (by simpa using hf₀ x hx)]
      exact Filter.image_mem_map <| hUo.mem_nhds hx
    -- Then `-f '' U` is a neighborhood of `-f x`.
    rw [nhds_neg, eventually_neg]
    -- This neighborhood has to be disjoint with `f '' U`,
    -- because `f a = - f b` implies `a = (f a) ^ 2 = (- f b) ^ 2 = b`, hence `f a = f b = 0`,
    -- which is impossible.
    filter_upwards [this]
    rintro - ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl : a = b := by
      rw [← hf_inv b, hab]
      simp [hf_inv a]
    refine hf₀ a ha ?_
    linear_combination hab / 2
  · simpa [(hdf z hz).hasDerivAt.deriv] using hf₀ z hz

/-- Proof of the Riemann Mapping Theorem, step 2.

If `U` is an open simply connected subset of `ℂ` which is not the whole field,
then there exists a map `f : ℂ → ℂ` such that

* `f` maps `U` to the unit disk;
* `f` is injective on `U`;
* `f` is differentiable on `U` with nonzero derivative.
-/
lemma exists_mapsTo_unitBall_injOn_deriv_ne_zero {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) :
    ∃ f : ℂ → ℂ, MapsTo f U (ball 0 1) ∧ InjOn f U ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  -- Take a continuous branch of the square root on `U`.
  -- It is injective, differentiable function on `U`, and `f '' U` isn't dense in `ℂ`.
  rcases exists_injective_not_dense_image_deriv_ne_zero hUo hUc hU with ⟨f, hf_inj, hfd, hdf⟩
  -- Choose a closed ball `Metric.closedBall x ε`, `ε > 0`, that is disjoint with `f '' U`.
  obtain ⟨x, ε, hε₀, hε⟩ : ∃ (x : ℂ) (ε : ℝ), 0 < ε ∧ ∀ a ∈ U, ε < dist (f a) x := by
    simpa [Dense, mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall] using hfd
  have hfx : ∀ z ∈ U, f z ≠ x := fun z hz ↦ by simpa using hε₀.trans (hε z hz)
  -- Then `z ↦ ε / (f z - x)` satisfies all the assertions.
  use fun z ↦ ε / (f z - x)
  refine ⟨?mapsTo, ?injOn, ?deriv⟩
  case mapsTo =>
    intro z hz
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hε₀.le, div_lt_one₀]
    · simpa [dist_eq_norm] using hε z hz
    · simpa [sub_eq_zero] using hfx z hz
  case injOn =>
    intro z hz w hw heq
    simpa [div_eq_mul_inv, hε₀.ne', hf_inj.eq_iff] using heq
  case deriv =>
    intro z hz
    have hdz : DifferentiableAt ℂ f z := differentiableAt_of_deriv_ne_zero (hdf z hz)
    rw [(hasDerivAt_const _ _).fun_div (hdz.hasDerivAt.sub_const _) _ |>.deriv] <;>
      simp [*, ne_of_gt, sub_eq_zero]

/-- Each element of `SL(2, ℝ)` acts on the unit disc by a holomorphic map.
This is an auxiliary lemma for the proof of the Riemann Mapping Theorem. -/
theorem mdifferentiable_sl_smul (a : SL(2, ℝ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (a • · : UnitDisc → UnitDisc) :=
  (contMDiff_const_smul (n := 1) a).mdifferentiable one_ne_zero

/-- Proof of the Riemann Mapping Theorem, step 3.

If `U` is an open simply connected subset of `ℂ` which is not the whole plane and `x ∈ U`,
then there exists a map `f` from `ℂ` to the unit disc such that `f x = 0`,
`f` is injective and holomorphic on `U`, and the derivative of `f` at `x` is nonzero. -/
theorem exists_map_unitDisc_injOn_mfderiv_ne_zero {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) {x : ℂ} (hx : x ∈ U) :
    ∃ f : ℂ → UnitDisc, f x = 0 ∧ InjOn f U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U ∧
      mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0 := by
  classical
  have hUx : U ∈ 𝓝 x := hUo.mem_nhds hx
  obtain ⟨f, hf_inj, hfd, hf_deriv⟩ :
      ∃ f : ℂ → UnitDisc, InjOn f U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U ∧
        mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0 := by
    rcases exists_mapsTo_unitBall_injOn_deriv_ne_zero hUo hUc hU with ⟨f, hfU, hf_inj, hdf⟩
    set g : ℂ → UnitDisc := fun z ↦ if hz : z ∈ U then .mk (f z) (by simpa using hfU hz) else 0
    have hgf : EqOn (UnitDisc.coe ∘ g) f U := fun z hz ↦ by simp [g, hz]
    have hgd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U :=
      UnitDisc.mdifferentiableOn_iff_differentiableOn_coe_comp.mpr <| .congr (fun z hz ↦
        (differentiableAt_of_deriv_ne_zero (hdf z hz)).differentiableWithinAt) hgf
    refine ⟨g, .of_comp (f := g) (g := UnitDisc.coe) (hf_inj.congr hgf.symm), hgd, ?_⟩
    rw [Ne, UnitDisc.mfderiv_eq_zero_iff_deriv_coe_comp, (hgf.eventuallyEq_of_mem hUx).deriv_eq]
    exact hdf x hx
  -- Postcompose with a Möbius transformation `a` to get a map that sends `x` to zero.
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq SL(2, ℝ) (f x) 0
  have hafd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (a • f ·) U :=
    (mdifferentiable_sl_smul a).comp_mdifferentiableOn hfd
  refine ⟨(a • f ·), ha, (MulAction.injective a).comp_injOn hf_inj, hafd, fun h₀ ↦ hf_deriv ?_⟩
  -- If the derivative of `a • f` is zero, then so is the derivative of `f = a⁻¹ • (a • f)`.
  have hf_eq : (a⁻¹ • ·) ∘ (a • f ·) = f := by ext; simp
  have hcomp : mfderiv 𝓘(ℂ) 𝓘(ℂ) ((a⁻¹ • ·) ∘ (a • f ·)) x = 0 := by
    rw [mfderiv_comp x (mdifferentiable_sl_smul a⁻¹ _) (hafd.mdifferentiableAt hUx), h₀]
    exact ContinuousLinearMap.comp_zero _
  rwa [hf_eq] at hcomp

/-- Proof of the Riemann Mapping Theorem, step 4.

Let `f` be an injective holomorphic map from a simply connected domain `U` to the unit disc
such that `f x = 0` and `mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0`.
If `f` isn't surjective, then there exists another map `F` with the same properties
and a larger norm of the derivative at `x`.

Indeed, suppose that `f` omits a value `c`. Choose `a : SL(2, ℝ)` that sends `c` to zero,
a branch `g` of the square root of `a • f`, and `b : SL(2, ℝ)` that sends `g x` to zero.
Then `F = b • g` works, because `f = k ∘ F`, where `k w = a⁻¹ • (b⁻¹ • w) ^ 2`
is a non-injective self-map of the unit disc that fixes zero,
hence `‖deriv k 0‖ < 1` by the Schwarz lemma. -/
theorem exists_map_unitDisc_injOn_norm_deriv_gt {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) {x : ℂ} (hx : x ∈ U) {f : ℂ → UnitDisc}
    (hdf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hf₀ : f x = 0) (hf_inj : InjOn f U)
    (hdf₀ : mfderiv 𝓘(ℂ) 𝓘(ℂ) f x ≠ 0) (hsurj : ¬SurjOn f U univ) :
    ∃ g : ℂ → UnitDisc, g x = 0 ∧ InjOn g U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U ∧
      ‖deriv (UnitDisc.coe ∘ f) x‖ < ‖deriv (UnitDisc.coe ∘ g) x‖ := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ U, f z ≠ c := by simpa [SurjOn, eq_univ_iff_forall] using hsurj
  -- Send the omitted value `c` to zero, then take a branch `g` of the square root.
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq SL(2, ℝ) c 0
  have hafd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (a • f ·) U :=
    (mdifferentiable_sl_smul a).comp_mdifferentiableOn hdf
  have haf₀ : ∀ z ∈ U, a • f z ≠ 0 := fun z hz ↦ by
    rw [← ha, (MulAction.injective a).ne_iff]
    exact hc z hz
  obtain ⟨g, hgc, hgf⟩ := UnitDisc.exists_continuousOn_pow_eq hUc hUo
    hafd.continuousOn (by simpa using haf₀) 2
  have hg₀ : ∀ z ∈ U, g z ≠ 0 := by
    intro z hz hgz
    apply haf₀ z hz
    simp [← hgf, hgz]
  have hgd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U := by
    rw [UnitDisc.mdifferentiableOn_iff_differentiableOn_coe_comp] at hafd ⊢
    intro z hz
    refine (HasDerivAt.of_comp_left
      (UnitDisc.continuous_coe.continuousAt.comp <| hgc.continuousAt <| hUo.mem_nhds hz)
      (hasDerivAt_pow 2 _) (hafd.hasDerivAt <| hUo.mem_nhds hz) (by simpa using hg₀ z hz)
      (.of_forall fun w ↦ ?_)).differentiableAt.differentiableWithinAt
    simpa using congr(UnitDisc.coe $(hgf w))
  -- Postcompose with a Möbius transformation `b` to get a map that sends `x` to zero.
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq SL(2, ℝ) (g x) 0
  have hbgd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (b • g ·) U :=
    (mdifferentiable_sl_smul b).comp_mdifferentiableOn hgd
  refine ⟨(b • g ·), hb, (MulAction.injective b).comp_injOn fun z hz w hw hzw ↦ ?_, hbgd, ?_⟩
  · apply hf_inj hz hw
    apply MulAction.injective a
    simp [← hgf, hzw]
  -- The original map factors through the new one
  -- via a non-injective self-map `k` of the unit disc.
  set k : UnitDisc → UnitDisc := fun w ↦ a⁻¹ • (b⁻¹ • w) ^ (2 : ℕ+)
  have hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k := (mdifferentiable_sl_smul a⁻¹).comp <|
    (UnitDisc.mdifferentiable_pow 2).comp (mdifferentiable_sl_smul b⁻¹)
  set K : ℂ → ℂ := UnitDisc.coe ∘ k ∘ UnitDisc.ofComplex
  have hKk (w : UnitDisc) : K w = k w := by simp [K]
  have hKd : DifferentiableOn ℂ K (ball 0 1) :=
    UnitDisc.mdifferentiable_iff_differentiableOn_comp_ofComplex.mp <|
      UnitDisc.mdifferentiable_coe.comp hk
  have hcomp : UnitDisc.coe ∘ f = K ∘ (UnitDisc.coe ∘ (b • g ·)) := by
    ext z
    simp [hKk, k, hgf]
  have hK₀ : K 0 = 0 := by simpa [hf₀, hb] using (congrFun hcomp x).symm
  have hK_maps : MapsTo K (ball 0 1) (closedBall (K 0) 1) := by
    intro z hz
    lift z to UnitDisc using by simpa using hz
    simpa [hKk, hK₀] using (UnitDisc.norm_lt_one _).le
  have hK_inj : ¬InjOn K (ball 0 1) := by
    intro hinj
    set p : UnitDisc := .mk (1 / 2) (by norm_num)
    have hp : b • p = b • (-p) := by
      apply UnitDisc.coe_injective
      apply hinj (by simp [UnitDisc.norm_lt_one]) (by simp [UnitDisc.norm_lt_one])
      have : p ^ (2 : ℕ+) = (-p) ^ (2 : ℕ+) := by ext; simp
      simp [hKk, k, this]
    have := congr(($(MulAction.injective b hp) : ℂ))
    norm_num [p] at this
  have hK_deriv : ‖deriv K 0‖ < 1 := by
    simpa using norm_deriv_lt_div_of_mapsTo_ball_of_not_injOn hKd hK_maps one_pos one_pos hK_inj
  have hderiv : deriv (UnitDisc.coe ∘ f) x =
      deriv K 0 * deriv (UnitDisc.coe ∘ (b • g ·)) x := by
    rw [hcomp, deriv_comp _ _ <|
      (UnitDisc.mdifferentiableOn_iff_differentiableOn_coe_comp.mp hbgd).differentiableAt
        (hUo.mem_nhds hx)]
    · simp [hb]
    · exact hKd.differentiableAt <| isOpen_ball.mem_nhds <| by simp [UnitDisc.norm_lt_one]
  rw [hderiv, norm_mul]
  refine mul_lt_of_lt_one_left (norm_pos_iff.mpr fun h ↦ hdf₀ ?_) hK_deriv
  rw [UnitDisc.mfderiv_eq_zero_iff_deriv_coe_comp, hderiv, h, mul_zero]

public section

/-- Let `f i` be a family of complex differentiable functions on a set `U`
that are bounded on `U` by the same constant.
If `U` includes the `r`-thickening of a set `s`, `0 < r`,
then the family `f` is uniformly equicontinuous on `s`.

This follows from the Schwarz lemma applied to balls of radius `r` centered at points of `s`. -/
theorem uniformEquicontinuousOn_of_thickening_subset_of_forall_norm_le {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ι → E → F} {s U : Set E} {r : ℝ} (hr₀ : 0 < r) (hU : thickening r s ⊆ U)
    (hfd : ∀ i, DifferentiableOn ℂ (f i) U) (hf : ∃ C, ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ C) :
    UniformEquicontinuousOn f s := by
  have hsU : s ⊆ U := (self_subset_thickening hr₀ _).trans hU
  rw [(uniformity_basis_dist.inf_principal _).uniformEquicontinuousOn_iff uniformity_basis_dist_le]
  intro ε hε
  rcases hf with ⟨C, hC⟩
  rcases exists_pos_mul_lt hε (2 * C / r) with ⟨δ, hδ₀, hδ⟩
  use min δ r, by positivity
  simp only [mem_ofPred, mem_inter_iff, prodMk_mem_set_prod_eq]
  rintro x y ⟨hdist, hx, hy⟩ i
  rw [lt_min_iff] at hdist
  rw [thickening_eq_biUnion_ball, iUnion₂_subset_iff] at hU
  calc
    dist (f i x) (f i y) ≤ (2 * C / r) * dist x y := by
      apply dist_le_div_mul_dist_of_mapsTo_ball
      · exact (hfd i).mono (hU _ hy)
      · intro z hz
        rw [mem_closedBall, two_mul]
        exact dist_le_norm_add_norm _ _ |>.trans <|
          add_le_add (hC _ _ <| hU y hy hz) (hC _ _ <| hsU hy)
      · exact hdist.2
    _ ≤ _ := by
      grw [hdist.1]
      · exact hδ.le
      · have := (norm_nonneg _).trans (hC i x (hsU hx))
        positivity

/-- Let `f i` be a family of complex differentiable functions on a neighborhood `U` of `x`
that are bounded on `U` by the same constant.
Then the family `f` is equicontinuous at `x`. -/
theorem equicontinuousAt_of_forall_norm_le {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ι → E → F} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hfd : ∀ i, DifferentiableOn ℂ (f i) U) (hf : ∃ C, ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ C) :
    EquicontinuousAt f x := by
  rcases nhds_basis_ball.mem_iff.mp hU with ⟨r, hr₀, hr⟩
  have : thickening (r / 2) (ball x (r / 2)) ⊆ U := by
    grw [Metric.thickening_ball]
    rwa [add_halves]
  have := uniformEquicontinuousOn_of_thickening_subset_of_forall_norm_le (by positivity) this
    hfd hf |>.equicontinuousOn x (by simpa)
  rwa [EquicontinuousWithinAt, nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ (by positivity))] at this

open scoped UniformConvergence in
/-- *Riemann mapping theorem*:
if `U` is an open simply connected subset of `ℂ` which is not the whole plane and `x₀ ∈ U`,
then there exists a function `f : ℂ → ℂ` that is analytic on `U`,
maps `U` bijectively onto the open unit disc, and sends `x₀` to zero.

The map `f` is found by maximizing `‖deriv f x₀‖`
over the injective holomorphic maps from `U` to the unit disc that send `x₀` to zero.
The set of these maps is nonempty by step 3 of the proof,
and the maximum is attained by the Arzelà-Ascoli theorem and Hurwitz's theorem.
Finally, step 4 implies that the maximizer is surjective. -/
theorem exists_bijOn_unitBall_map_eq_zero {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hU : U ≠ univ) {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ∃ f : ℂ → ℂ, AnalyticOn ℂ f U ∧ BijOn f U (ball 0 1) ∧ f x₀ = 0 := by
  set 𝔖 : Set (Set ℂ) := {K | K ⊆ U ∧ IsCompact K}
  have h𝔖K : ∀ K ∈ 𝔖, IsCompact K := fun _ ↦ And.right
  set F : (ℂ →ᵤ[𝔖] ℂ) → (ℂ → ℂ) := fun f ↦ UniformOnFun.toFun _ f
  have hF : ∀ {f : ℂ →ᵤ[𝔖] ℂ} {s}, TendstoLocallyUniformlyOn F (F f) (𝓝[s] f) U := by
    intro f s
    have : Tendsto id (𝓝[s] f) (𝓝 f) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa [tendstoLocallyUniformlyOn_iff_forall_isCompact hUo,
      UniformOnFun.tendsto_iff_tendstoUniformlyOn, 𝔖] using this
  set s : Set (ℂ →ᵤ[𝔖] ℂ) :=
    {f : ℂ →ᵤ[𝔖] ℂ |
      MapsTo (F f) U (ball 0 1) ∧
      InjOn (F f) U ∧
      DifferentiableOn ℂ (F f) U ∧
      deriv (F f) x₀ ≠ 0 ∧
      F f x₀ = 0}
  have hsd : ∀ f ∈ s, DifferentiableOn ℂ (F f) U := fun f hf ↦ hf.2.2.1
  have hs_ne : s.Nonempty := by
    rcases exists_map_unitDisc_injOn_mfderiv_ne_zero hUo hUc hU hx₀ with
      ⟨f, hf₀, hf_inj, hfd, hf_deriv⟩
    exact ⟨UniformOnFun.ofFun 𝔖 (f ·), fun x hx ↦ (f x).property,
      by simpa [F, InjOn] using hf_inj,
      UnitDisc.mdifferentiableOn_iff_differentiableOn_coe_comp.mp hfd,
      mt UnitDisc.mfderiv_eq_zero_iff_deriv_coe_comp.mpr hf_deriv,
      by simp [F, hf₀]⟩
  have hcmpct := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding h𝔖K (X := ℂ) (s := s) (F := F)
    .id ?eqcont ?bdd
  case eqcont =>
    rintro K ⟨hKU, -⟩ z hz
    refine equicontinuousAt_of_forall_norm_le (hUo.mem_nhds <| hKU hz) (fun i ↦ hsd _ i.property)
      ⟨1, fun i z hz ↦ le_of_lt ?_⟩ |>.equicontinuousWithinAt _
    simpa using i.property.1 hz
  case bdd =>
    intro K hK x hx
    exact ⟨closedBall 0 1, isCompact_closedBall _ _, fun i hi ↦
      ball_subset_closedBall <| hi.1 (hK.1 hx)⟩
  have hcl : closure s ⊆
      {f | MapsTo (F f) U (ball 0 1) ∧
           ((∃ C, EqOn (F f) (const ℂ C) U) ∨ InjOn (F f) U) ∧
           DifferentiableOn ℂ (F f) U ∧
           F f x₀ = 0} := by
    intro f hf
    rw [mem_closure_iff_nhdsWithin_neBot] at hf
    have htendsto : TendstoLocallyUniformlyOn F (F f) (𝓝[s] f) U := hF
    have hdf : DifferentiableOn ℂ (F f) U := htendsto.differentiableOn
      (eventually_mem_nhdsWithin.mono hsd) hUo
    have hf_le : ∀ z ∈ U, ‖F f z‖ ≤ 1 := by
      intro z hz
      refine le_of_tendsto (htendsto.tendsto_at hz).norm <| eventually_mem_nhdsWithin.mono ?_
      intro g hg
      apply le_of_lt
      simpa using hg.1 hz
    have hfx₀ : F f x₀ = 0 := by
      refine tendsto_nhds_unique (htendsto.tendsto_at hx₀) ?_
      refine tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun g hg ↦ ?_
      exact hg.2.2.2.2.symm
    refine ⟨?_, ?_, hdf, hfx₀⟩
    · by_contra hf_ball
      obtain ⟨z, hzU, hz⟩ : ∃ z ∈ U, 1 ≤ ‖F f z‖ := by simpa [MapsTo] using hf_ball
      have : IsMaxOn (‖F f ·‖) U z := by
        intro y hy
        simpa using (hf_le y hy).trans hz
      have : F f x₀ = F f z := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        hUc.isPathConnected.isConnected.isPreconnected hUo hdf hzU this hx₀
      norm_num [← this, hfx₀] at hz
    · exact eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn hUo
        hUc.isPathConnected.isConnected.isPreconnected
        (eventually_mem_nhdsWithin.mono fun g (hg : g ∈ s) ↦ hg.2.1)
        (eventually_mem_nhdsWithin.mono hsd)
        htendsto
  have hcont : ContinuousOn (fun f ↦ ‖deriv (F f) x₀‖) (closure s) := by
    refine .mono (.norm fun f hf ↦ ?_) hcl
    refine TendstoLocallyUniformlyOn.tendsto_at (.deriv hF ?_ hUo) hx₀
    refine eventually_mem_nhdsWithin.mono fun g hg ↦ ?_
    exact hg.2.2.1
  rcases hcmpct.exists_isMaxOn hs_ne.closure hcont with ⟨f₀, hf₀_mem, hf₀_max⟩
  have hdf₀_x₀ : 0 < ‖deriv (F f₀) x₀‖ := by
    rcases hs_ne with ⟨f', hf'⟩
    refine lt_of_lt_of_le ?_ (hf₀_max <| subset_closure hf')
    simpa using hf'.2.2.2.1
  rcases hcl hf₀_mem with ⟨hf₀_mapsTo, hf₀_inj, hf₀_diff, hf₀_x₀⟩
  replace hf₀_inj : InjOn (F f₀) U := by
    refine hf₀_inj.resolve_left ?_
    rintro ⟨C, hC⟩
    rw [hC.eventuallyEq_of_mem (hUo.mem_nhds hx₀) |>.deriv_eq] at hdf₀_x₀
    unfold const at hdf₀_x₀
    simp at hdf₀_x₀
  refine ⟨F f₀, hf₀_diff.analyticOn hUo, ⟨hf₀_mapsTo, hf₀_inj, ?_⟩, hf₀_x₀⟩
  by_contra hsurj
  clear hf₀_mem
  rw [isMaxOn_iff] at hf₀_max
  wlog hf₀_lt : ∀ z, ‖F f₀ z‖ < 1 generalizing f₀
  · classical
    have hderiv : deriv (U.indicator (F f₀)) x₀ = deriv (F f₀) x₀ :=
      U.eqOn_indicator.eventuallyEq_of_mem (hUo.mem_nhds hx₀) |>.deriv_eq
    apply this (UniformOnFun.ofFun _ <| U.indicator (F f₀))
    · simpa [hderiv, F] using hf₀_max
    · simpa [hderiv, F] using hdf₀_x₀
    · simpa [F, U.eqOn_indicator.mapsTo_iff]
    · simpa [F, differentiableOn_congr U.eqOn_indicator]
    · simp [F, hf₀_x₀]
    · simpa [F, U.eqOn_indicator.injOn_iff]
    · simpa [F, U.eqOn_indicator.surjOn_iff]
    · intro z
      by_cases hz : z ∈ U <;> simp [F, hz, mem_ball_zero_iff.mp (hf₀_mapsTo _)]
  lift F f₀ to ℂ → UnitDisc using hf₀_lt with f hf
  replace hsurj : ¬SurjOn f U univ := by
    simpa [SurjOn, eq_univ_iff_forall, subset_def, UnitDisc.exists, ← UnitDisc.coe_inj] using hsurj
  rcases exists_map_unitDisc_injOn_norm_deriv_gt hUo hUc hx₀
    (UnitDisc.mdifferentiableOn_iff_differentiableOn_coe_comp.mpr hf₀_diff)
    (by simpa using hf₀_x₀) (by simpa [InjOn] using hf₀_inj)
    (mt UnitDisc.mfderiv_eq_zero_iff_deriv_coe_comp.mp <| norm_pos_iff.mp hdf₀_x₀) hsurj with
    ⟨g, hg₀, hg_inj, hdg, hg_lt⟩
  refine hf₀_max (UniformOnFun.ofFun _ (g · : ℂ → ℂ)) (subset_closure ?_) |>.not_gt hg_lt
  refine ⟨fun z _ ↦ (g z).property, by simpa [F, InjOn] using hg_inj,
    UnitDisc.mdifferentiableOn_iff_differentiableOn_coe_comp.mp hdg, ?_, by simpa [F] using hg₀⟩
  rw [← norm_pos_iff]
  exact (norm_nonneg _).trans_lt hg_lt

/-- *Riemann mapping theorem*, diffeomorphism version:
if `U` is an open simply connected subset of `ℂ` which is not the whole plane and `x₀ ∈ U`,
then there exists an analytic diffeomorphism between `U` and the unit disc that sends `x₀` to zero.

See also `exists_bijOn_unitBall_map_eq_zero` for a version about functions `ℂ → ℂ`. -/
theorem exists_diffeomorph_unitDisc_map_eq_zero {U : Opens ℂ} [SimplyConnectedSpace U]
    (hU : U ≠ ⊤) (x₀ : U) : ∃ Φ : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ UnitDisc, Φ x₀ = 0 := by
  obtain ⟨f, hfa, hbij, hf₀⟩ := exists_bijOn_unitBall_map_eq_zero U.isOpen
    (show IsSimplyConnected (U : Set ℂ) from ‹_›) (by simpa using hU) x₀.property
  have hfd : DifferentiableOn ℂ f U := hfa.differentiableOn
  have hw (w : UnitDisc) : (w : ℂ) ∈ ball (0 : ℂ) 1 := by simpa using w.norm_lt_one
  have hright : RightInvOn (invFunOn f U) f (ball 0 1) := hbij.surjOn.rightInvOn_invFunOn
  have hmaps : MapsTo (invFunOn f U) (ball 0 1) U := hbij.surjOn.mapsTo_invFunOn
  set F : U → UnitDisc := fun x ↦ .mk (f x) (by simpa using hbij.mapsTo x.property)
  refine ⟨{
    toFun := F
    invFun w := ⟨invFunOn f U w, hmaps (hw w)⟩
    left_inv x := Subtype.ext <| by simpa [F] using hbij.injOn.leftInvOn_invFunOn x.property
    right_inv w := UnitDisc.coe_injective <| by simpa [F] using hright (hw w)
    contMDiff_toFun := UnitDisc.contMDiff_coe_comp_iff.mp fun x ↦ contMDiffAt_subtype_iff.mpr
      (hfd.analyticAt (U.isOpen.mem_nhds x.property)).contDiffAt.contMDiffAt
    contMDiff_invFun w := ?_ }, ?_⟩
  · refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).mp ?_
    have := hfd.analyticAt_invFunOn U.isOpen hbij.injOn (hmaps (hw w))
    rw [hright (hw w)] at this
    exact this.contDiffAt.contMDiffAt.comp w (UnitDisc.contMDiff_coe w)
  · change F x₀ = 0
    simp [F, hf₀]

end

end Complex
