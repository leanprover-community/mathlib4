/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
module

public import Mathlib.Analysis.Complex.UnitDisc.HomeomorphHalfPlane
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Manifold structure on the unit disc

In this file we define the complex manifold structure on the unit disc
and prove that the following maps are holomorphic:

* the Möbius transformation `Complex.UnitDisc.homeomorphUpperHalfPlane`
  between the unit disc and the upper half-plane, and its inverse,
  see also `Complex.UnitDisc.diffeomorphUpperHalfPlane` for a bundled version;
* the action of each element of `SL(2, ℝ)`, `GL(2, ℝ)⁺`, `Circle`, and the closed unit disc,
  formulated as `ContMDiffConstSMul` instances;
* multiplication, negation, and the power maps `z ↦ z ^ n`.

We also relate smoothness and differentiability of maps to and from the unit disc
to the same properties of the corresponding maps to and from `ℂ`:

* lemmas called `*_coe_comp_iff` deal with `UnitDisc.coe ∘ f`, where `f : M → 𝔻`;
* lemmas called `*_comp_ofComplex_iff` deal with `f ∘ UnitDisc.ofComplex`, where `f : 𝔻 → M`.

In both cases, `M` is an arbitrary manifold. If `M` is a normed space, then one can use lemmas like
`mdifferentiableAt_iff_differentiableAt` to further rewrite the statement in terms of
differentiability in the sense of normed spaces.
-/

public section

open Function Metric Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane

namespace Complex.UnitDisc

variable {n : ℕ∞ω}

/-! ## Instances and smoothness of maps to and from `ℂ` -/

noncomputable instance : ChartedSpace ℂ 𝔻 :=
  isOpenEmbedding_coe.singletonChartedSpace

instance : IsManifold 𝓘(ℂ) ω 𝔻 :=
  isOpenEmbedding_coe.isManifold_singleton

/-- The inclusion map `𝔻 → ℂ` is a map of `C^n` manifolds. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n ((↑) : 𝔻 → ℂ) :=
  fun _ ↦ contMDiffAt_extChartAt

/-- The inclusion map `𝔻 → ℂ` is a differentiable map of manifolds. -/
theorem mdifferentiable_coe : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((↑) : 𝔻 → ℂ) :=
  contMDiff_coe.mdifferentiable one_ne_zero

theorem contMDiffAt_ofComplex {z : ℂ} (hz : ‖z‖ < 1) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n ofComplex z := by
  rw [contMDiffAt_iff]
  constructor
  · rw [isEmbedding_coe.continuousAt_iff]
    exact continuousAt_id.congr (eventuallyEq_coe_comp_ofComplex hz).symm
  · simpa using! contDiffAt_id.congr_of_eventuallyEq (eventuallyEq_coe_comp_ofComplex hz)

theorem contMDiffOn_ofComplex : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) n ofComplex (ball 0 1) :=
  fun _ hz ↦ (contMDiffAt_ofComplex (mem_ball_zero_iff.mp hz)).contMDiffWithinAt

theorem mdifferentiableAt_ofComplex {z : ℂ} (hz : ‖z‖ < 1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ofComplex z :=
  (contMDiffAt_ofComplex hz).mdifferentiableAt one_ne_zero

theorem mdifferentiableOn_ofComplex : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ofComplex (ball 0 1) :=
  contMDiffOn_ofComplex.mdifferentiableOn one_ne_zero

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℂ E H}

/-! ## Maps from the unit disc to a manifold -/

section Domain

variable {f : 𝔻 → M} {s : Set 𝔻} {z : 𝔻}

@[simp]
theorem contMDiffWithinAt_comp_ofComplex_iff :
    ContMDiffWithinAt 𝓘(ℂ) I n (f ∘ ofComplex) (UnitDisc.coe '' s) z ↔
      ContMDiffWithinAt 𝓘(ℂ) I n f s z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using
      h.comp z (contMDiff_coe z).contMDiffWithinAt (mapsTo_image _ _)
  · refine ContMDiffWithinAt.comp (t := s) _ (by simpa using h)
      (contMDiffAt_ofComplex z.norm_lt_one).contMDiffWithinAt ?_
    simp [MapsTo]

@[simp]
theorem contMDiffAt_comp_ofComplex_iff :
    ContMDiffAt 𝓘(ℂ) I n (f ∘ ofComplex) z ↔ ContMDiffAt 𝓘(ℂ) I n f z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using h.comp z (contMDiff_coe z)
  · exact ContMDiffAt.comp _ (by simpa using h) (contMDiffAt_ofComplex z.norm_lt_one)

@[simp]
theorem contMDiffOn_comp_ofComplex_iff :
    ContMDiffOn 𝓘(ℂ) I n (f ∘ ofComplex) (UnitDisc.coe '' s) ↔ ContMDiffOn 𝓘(ℂ) I n f s := by
  simp only [ContMDiffOn, forall_mem_image, contMDiffWithinAt_comp_ofComplex_iff]

@[simp]
theorem contMDiffOn_comp_ofComplex_ball_iff :
    ContMDiffOn 𝓘(ℂ) I n (f ∘ ofComplex) (ball 0 1) ↔ ContMDiff 𝓘(ℂ) I n f := by
  rw [← range_coe, ← image_univ, contMDiffOn_comp_ofComplex_iff, contMDiffOn_univ]

@[simp]
theorem mdifferentiableWithinAt_comp_ofComplex_iff :
    MDifferentiableWithinAt 𝓘(ℂ) I (f ∘ ofComplex) (UnitDisc.coe '' s) z ↔
      MDifferentiableWithinAt 𝓘(ℂ) I f s z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using
      h.comp z (mdifferentiable_coe z).mdifferentiableWithinAt (mapsTo_image _ _)
  · refine MDifferentiableWithinAt.comp (u := s) _ (by simpa using h)
      (mdifferentiableAt_ofComplex z.norm_lt_one).mdifferentiableWithinAt ?_
    simp [subset_def]

@[simp]
theorem mdifferentiableAt_comp_ofComplex_iff :
    MDifferentiableAt 𝓘(ℂ) I (f ∘ ofComplex) z ↔ MDifferentiableAt 𝓘(ℂ) I f z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using h.comp z (mdifferentiable_coe z)
  · exact MDifferentiableAt.comp _ (by simpa using h) (mdifferentiableAt_ofComplex z.norm_lt_one)

@[simp]
theorem mdifferentiableOn_comp_ofComplex_iff :
    MDifferentiableOn 𝓘(ℂ) I (f ∘ ofComplex) (UnitDisc.coe '' s) ↔
      MDifferentiableOn 𝓘(ℂ) I f s := by
  simp only [MDifferentiableOn, forall_mem_image, mdifferentiableWithinAt_comp_ofComplex_iff]

@[simp]
theorem mdifferentiableOn_comp_ofComplex_ball_iff :
    MDifferentiableOn 𝓘(ℂ) I (f ∘ ofComplex) (ball 0 1) ↔ MDifferentiable 𝓘(ℂ) I f := by
  rw [← range_coe, ← image_univ, mdifferentiableOn_comp_ofComplex_iff, mdifferentiableOn_univ]

end Domain

/-! ## Maps from a manifold to the unit disc -/

section Codomain

variable {f : M → 𝔻} {s : Set M} {x : M}

@[simp]
theorem contMDiffWithinAt_coe_comp_iff :
    ContMDiffWithinAt I 𝓘(ℂ) n (UnitDisc.coe ∘ f) s x ↔ ContMDiffWithinAt I 𝓘(ℂ) n f s x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (contMDiff_coe _).comp_contMDiffWithinAt x h⟩
  simpa [Function.comp_def] using
    (contMDiffAt_ofComplex (f x).norm_lt_one).comp_contMDiffWithinAt x h

@[simp]
theorem contMDiffAt_coe_comp_iff :
    ContMDiffAt I 𝓘(ℂ) n (UnitDisc.coe ∘ f) x ↔ ContMDiffAt I 𝓘(ℂ) n f x := by
  simp only [← contMDiffWithinAt_univ, contMDiffWithinAt_coe_comp_iff]

@[simp]
theorem contMDiffOn_coe_comp_iff :
    ContMDiffOn I 𝓘(ℂ) n (UnitDisc.coe ∘ f) s ↔ ContMDiffOn I 𝓘(ℂ) n f s := by
  simp only [ContMDiffOn, contMDiffWithinAt_coe_comp_iff]

@[simp]
theorem contMDiff_coe_comp_iff :
    ContMDiff I 𝓘(ℂ) n (UnitDisc.coe ∘ f) ↔ ContMDiff I 𝓘(ℂ) n f := by
  simp only [ContMDiff, contMDiffAt_coe_comp_iff]

@[simp]
theorem mdifferentiableWithinAt_coe_comp_iff :
    MDifferentiableWithinAt I 𝓘(ℂ) (UnitDisc.coe ∘ f) s x ↔
      MDifferentiableWithinAt I 𝓘(ℂ) f s x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (mdifferentiable_coe _).comp_mdifferentiableWithinAt x h⟩
  simpa [Function.comp_def] using
    (mdifferentiableAt_ofComplex (f x).norm_lt_one).comp_mdifferentiableWithinAt x h

@[simp]
theorem mdifferentiableAt_coe_comp_iff :
    MDifferentiableAt I 𝓘(ℂ) (UnitDisc.coe ∘ f) x ↔ MDifferentiableAt I 𝓘(ℂ) f x := by
  simp only [← mdifferentiableWithinAt_univ, mdifferentiableWithinAt_coe_comp_iff]

@[simp]
theorem mdifferentiableOn_coe_comp_iff :
    MDifferentiableOn I 𝓘(ℂ) (UnitDisc.coe ∘ f) s ↔ MDifferentiableOn I 𝓘(ℂ) f s := by
  simp only [MDifferentiableOn, mdifferentiableWithinAt_coe_comp_iff]

@[simp]
theorem mdifferentiable_coe_comp_iff :
    MDifferentiable I 𝓘(ℂ) (UnitDisc.coe ∘ f) ↔ MDifferentiable I 𝓘(ℂ) f := by
  simp only [MDifferentiable, mdifferentiableAt_coe_comp_iff]

end Codomain

/-! ## Algebraic operations -/

instance : ContMDiffMul 𝓘(ℂ) ω 𝔻 where
  contMDiff_mul := contMDiff_coe_comp_iff.mp <|
    (contMDiff_coe.comp contMDiff_fst).mul (contMDiff_coe.comp contMDiff_snd)

theorem contMDiff_neg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (- · : 𝔻 → 𝔻) :=
  contMDiff_coe_comp_iff.mp fun z ↦ contDiff_neg.contDiffAt.comp_contMDiffAt (contMDiff_coe z)

theorem mdifferentiable_neg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (- · : 𝔻 → 𝔻) :=
  contMDiff_neg.mdifferentiable one_ne_zero

theorem contMDiff_pow (k : ℕ+) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (· ^ k : 𝔻 → 𝔻) :=
  contMDiff_coe_comp_iff.mp fun z ↦
    (contDiff_id.pow (k : ℕ)).contDiffAt.comp_contMDiffAt (contMDiff_coe z)

theorem mdifferentiable_pow (k : ℕ+) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (· ^ k : 𝔻 → 𝔻) :=
  (contMDiff_pow k).mdifferentiable one_ne_zero

/-! ## Diffeomorphism to the upper half-plane -/

theorem contMDiff_homeomorphUpperHalfPlane : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n homeomorphUpperHalfPlane := by
  intro z
  have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n (fun z : 𝔻 ↦ (homeomorphUpperHalfPlane z : ℂ)) z := by
    simp only [coe_homeomorphUpperHalfPlane_apply]
    have hz : (1 - z : ℂ) ≠ 0 := by simp [sub_eq_zero, z.coe_ne_one.symm]
    have : ContDiffAt ℂ n (fun w : ℂ ↦ I * (1 + w) / (1 - w)) z := by
      fun_prop (disch := assumption)
    exact this.comp_contMDiffAt (contMDiff_coe z)
  simpa [Function.comp_def] using
    (UpperHalfPlane.contMDiffAt_ofComplex (homeomorphUpperHalfPlane z).im_pos).comp z h

theorem contMDiff_homeomorphUpperHalfPlane_symm :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n homeomorphUpperHalfPlane.symm := by
  refine contMDiff_coe_comp_iff.mp fun z ↦ ?_
  have hz : z + I ≠ 0 := (z + .I).ne_zero
  have : ContDiffAt ℂ n (fun w : ℂ ↦ (w - I) / (w + I)) z := by fun_prop
  exact (this.comp_contMDiffAt (UpperHalfPlane.contMDiff_coe z)).congr_of_eventuallyEq <|
    .of_forall coe_homeomorphUpperHalfPlane_symm_apply

theorem mdifferentiable_homeomorphUpperHalfPlane :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) homeomorphUpperHalfPlane :=
  contMDiff_homeomorphUpperHalfPlane.mdifferentiable one_ne_zero

theorem mdifferentiable_homeomorphUpperHalfPlane_symm :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) homeomorphUpperHalfPlane.symm :=
  contMDiff_homeomorphUpperHalfPlane_symm.mdifferentiable one_ne_zero

/-- The Möbius transformation `Complex.UnitDisc.homeomorphUpperHalfPlane`
between the unit disc and the upper half-plane, bundled as an analytic diffeomorphism. -/
noncomputable def diffeomorphUpperHalfPlane : 𝔻 ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toEquiv := homeomorphUpperHalfPlane.toEquiv
  contMDiff_toFun := contMDiff_homeomorphUpperHalfPlane
  contMDiff_invFun := contMDiff_homeomorphUpperHalfPlane_symm

@[simp]
theorem toHomeomorph_diffeomorphUpperHalfPlane :
    diffeomorphUpperHalfPlane.toHomeomorph = homeomorphUpperHalfPlane := by
  rfl

@[simp]
theorem coe_diffeomorphUpperHalfPlane :
    ⇑diffeomorphUpperHalfPlane = homeomorphUpperHalfPlane := by
  rfl

@[simp]
theorem coe_diffeomorphUpperHalfPlane_symm :
    ⇑diffeomorphUpperHalfPlane.symm = homeomorphUpperHalfPlane.symm := by
  rfl

/-! ## Group actions

In this section we show that various groups act on `𝔻` by holomorphic maps.

Matrices with negative determinant act on `𝔻` by antiholomorphic maps,
so for `GL (Fin 2) ℝ` and `PGL(2, ℝ)` we prove lemmas that assume positivity of the determinant
instead of providing `ContMDiffConstSMul` instances.

TODO: prove that the actions are analytic in both variables.
-/

/-- Each element of `GL(2, ℝ)` with positive determinant acts on the unit disc by a `C^n` map. -/
theorem contMDiff_gl_smul {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (g • · : 𝔻 → 𝔻) :=
  contMDiff_homeomorphUpperHalfPlane_symm.comp <|
    (UpperHalfPlane.contMDiff_smul hg).comp contMDiff_homeomorphUpperHalfPlane

/-- Each element of `PGL(2, ℝ)` with positive determinant acts on the unit disc by a `C^n` map. -/
theorem contMDiff_pgl_smul {g : PGL(2, ℝ)} (hg : g.signDet = 1) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (g • · : 𝔻 → 𝔻) := by
  cases g with
  | mk g =>
    simp only [pglMk_smul]
    exact contMDiff_gl_smul <| by simpa [Units.ext_iff, sign_eq_one_iff] using hg

instance : ContMDiffConstSMul 𝓘(ℂ) ω GL(2, ℝ)⁺ 𝔻 where
  contMDiff_const_smul g := contMDiff_gl_smul g.property

instance : ContMDiffConstSMul 𝓘(ℂ) ω SL(2, ℝ) 𝔻 where
  contMDiff_const_smul g := contMDiff_homeomorphUpperHalfPlane_symm.comp <|
    (UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ g) (by simp)).comp
      contMDiff_homeomorphUpperHalfPlane

instance : ContMDiffConstSMul 𝓘(ℂ) ω 𝕔𝔻 𝔻 where
  contMDiff_const_smul _ := contMDiff_coe_comp_iff.mp fun z ↦
    (contDiff_const.mul contDiff_id).contDiffAt.comp_contMDiffAt (contMDiff_coe z)

instance : ContMDiffConstSMul 𝓘(ℂ) ω Circle 𝔻 where
  contMDiff_const_smul _ := contMDiff_coe_comp_iff.mp fun z ↦
    (contDiff_const.mul contDiff_id).contDiffAt.comp_contMDiffAt (contMDiff_coe z)

end Complex.UnitDisc
