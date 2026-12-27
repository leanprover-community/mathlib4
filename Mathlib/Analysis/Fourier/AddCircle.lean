/-
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, David Loeffler
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier analysis on the additive circle

This file contains basic results on Fourier series for functions on the additive circle
`AddCircle T = ℝ / ℤ • T`.

## Main definitions

* `AddCircle.haarAddCircle`, Haar measure on `AddCircle T`, normalized to have total measure `1`.
  Note that this is not the same normalisation
  as the standard measure defined in `IntervalIntegral.Periodic`,
  so we do not declare it as a `MeasureSpace` instance, to avoid confusion.
* for `n : ℤ`, `AddCircle.fourier n` is the monomial `fun x => exp (2 π i n x / T)`,
  bundled as a continuous map from `AddCircle T` to `ℂ`.
* `AddCircle.fourierBasis` is the Hilbert basis of `Lp ℂ 2 haarAddCircle` given by the images of
  the monomials `fourier n`.
* `AddCircle.fourierCoeff f n`, for `f : AddCircle T → E` (with `E` a complete normed `ℂ`-vector
  space), is the `n`-th Fourier coefficient of `f`, defined as an integral over `AddCircle T`. The
  lemma `AddCircle.fourierCoeff_eq_intervalIntegral` expresses this as an integral over
  `[a, a + T]` for any real `a`.
* `AddCircle.fourierCoeffOn`, for `f : ℝ → E` and `a < b` reals, is the `n`-th Fourier
  coefficient of the unique periodic function of period `b - a` which agrees with `f` on `(a, b]`.
  The lemma `AddCircle.fourierCoeffOn_eq_integral` expresses this as an integral over `[a, b]`.

## Main statements

The theorem `AddCircle.span_fourier_closure_eq_top` states that the span of the monomials
`fourier n` is dense in `C(AddCircle T, ℂ)`, i.e. that its `Submodule.topologicalClosure` is `⊤`.
This follows from the Stone-Weierstrass theorem after checking that the span is a subalgebra, is
closed under conjugation, and separates points.

Using this and general theory on approximation of Lᵖ functions by continuous functions, we deduce
(`AddCircle.span_fourierLp_closure_eq_top`) that for any `1 ≤ p < ∞`, the span of the Fourier
monomials is dense in the Lᵖ space of `AddCircle T`. For `p = 2` we show
(`AddCircle.orthonormal_fourier`) that the monomials are also orthonormal, so they form a Hilbert
basis for L², which is named as `AddCircle.fourierBasis`; in particular, for `L²` functions `f`,
the Fourier series of `f` converges to `f` in the `L²` topology
(`AddCircle.hasSum_fourier_series_L2`). Parseval's identity, `AddCircle.hasSum_sq_fourierCoeff`, is
a direct consequence.

For continuous maps `f : AddCircle T → ℂ`, the theorem
`AddCircle.hasSum_fourier_series_of_summable` states that if the sequence of Fourier
coefficients of `f` is summable, then the Fourier series `∑ (i : ℤ), fourierCoeff f i * fourier i`
converges to `f` in the uniform-convergence topology of `C(AddCircle T, ℂ)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate Real

open TopologicalSpace ContinuousMap MeasureTheory MeasureTheory.Measure Algebra Submodule Set

variable {T : ℝ}

namespace AddCircle

/-! ### Measure on `AddCircle T`

In this file we use the Haar measure on `AddCircle T` normalised to have total measure 1 (which is
*not* the same as the standard measure defined in `Topology.Instances.AddCircle`). -/

variable [hT : Fact (0 < T)]

/-- Haar measure on the additive circle, normalised to have total measure 1. -/
def haarAddCircle : Measure (AddCircle T) :=
  addHaarMeasure ⊤
deriving IsAddHaarMeasure

instance : IsProbabilityMeasure (@haarAddCircle T _) :=
  IsProbabilityMeasure.mk addHaarMeasure_self

/-- A continuous additive equivalence of additive circles preserves their normalised Haar
measures. -/
theorem measurePreserving_addEquiv {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
    (e : AddCircle p ≃+ AddCircle q) (he : Continuous e) :
    MeasurePreserving e haarAddCircle haarAddCircle := by
  refine ⟨he.measurable, ?_⟩
  have : IsAddHaarMeasure (Measure.map e haarAddCircle) :=
    isAddHaarMeasure_map_of_isFiniteMeasure haarAddCircle e.toAddMonoidHom he e.surjective
  have : IsProbabilityMeasure (Measure.map e haarAddCircle) := inferInstance
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The canonical rescaling of additive circles preserves their normalised Haar measures. -/
theorem measurePreserving_equivAddCircle {p q : ℝ} [hp : Fact (0 < p)] [hq : Fact (0 < q)] :
    MeasurePreserving (equivAddCircle p q hp.out.ne' hq.out.ne') haarAddCircle haarAddCircle :=
  measurePreserving_addEquiv _ (continuous_equivAddCircle ..)

theorem volume_eq_smul_haarAddCircle :
    (volume : Measure (AddCircle T)) = ENNReal.ofReal T • (@haarAddCircle T _) :=
  rfl

lemma integral_haarAddCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AddCircle T → E} : ∫ t, f t ∂haarAddCircle = T⁻¹ • ∫ t, f t := by
  rw [volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal hT.out.le,
    inv_smul_smul₀ hT.out.ne']

end AddCircle

namespace MeasureTheory

lemma memLp_haarAddCircle_iff [hT : Fact (0 < T)] {f : AddCircle T → ℂ} {p : ℝ≥0∞} :
    MemLp f p AddCircle.haarAddCircle ↔ MemLp f p := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  have hT' := hT.out
  refine ⟨fun h ↦ h.smul_measure (by finiteness), fun h ↦ ?_⟩
  have := h.smul_measure (c := (ENNReal.ofReal T)⁻¹) (by finiteness)
  rwa [smul_smul, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_smul] at this

alias ⟨MemLp.of_haarAddCircle, MemLp.haarAddCircle⟩ := memLp_haarAddCircle_iff

end MeasureTheory

namespace AddCircle

section Monomials

/-- The family of exponential monomials `fun x => exp (2 π i n x / T)`, parametrized by `n : ℤ` and
considered as bundled continuous maps from `ℝ / ℤ • T` to `ℂ`. -/
def fourier (n : ℤ) : C(AddCircle T, ℂ) where
  toFun x := toCircle (n • x :)
  continuous_toFun := continuous_induced_dom.comp <| continuous_toCircle.comp <| continuous_zsmul _

@[simp]
theorem fourier_apply {n : ℤ} {x : AddCircle T} : fourier n x = toCircle (n • x :) :=
  rfl

-- simp normal form is `fourier_coe_apply'`
theorem fourier_coe_apply {n : ℤ} {x : ℝ} :
    fourier n (x : AddCircle T) = Complex.exp (2 * π * Complex.I * n * x / T) := by
  rw [fourier_apply, ← QuotientAddGroup.mk_zsmul, toCircle, Function.Periodic.lift_coe,
    Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, zsmul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  simp
  congr 1; ring

@[simp]
theorem fourier_coe_apply' {n : ℤ} {x : ℝ} :
    toCircle (n • (x : AddCircle T) :) = Complex.exp (2 * π * Complex.I * n * x / T) := by
  rw [← fourier_apply]; exact fourier_coe_apply

/-- Rescaling the period of an additive circle preserves its Fourier characters. -/
theorem fourier_equivAddCircle {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (n : ℤ) (x : AddCircle p) :
    fourier n (equivAddCircle p q hp hq x) = fourier n x := by
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [equivAddCircle_apply_mk, fourier_coe_apply, fourier_coe_apply]
    congr 1
    push_cast
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    field_simp

-- simp normal form is `fourier_zero'`
theorem fourier_zero {x : AddCircle T} : fourier 0 x = 1 := by
  simp

theorem fourier_zero' : @toCircle T 0 = (1 : ℂ) := by
  simp

-- simp normal form is *also* `fourier_zero'`
theorem fourier_eval_zero (n : ℤ) : fourier n (0 : AddCircle T) = 1 := by
  rw [← QuotientAddGroup.mk_zero, fourier_coe_apply, Complex.ofReal_zero, mul_zero,
    zero_div, Complex.exp_zero]

theorem fourier_one {x : AddCircle T} : fourier 1 x = toCircle x := by rw [fourier_apply, one_zsmul]

-- simp normal form is `fourier_neg'`
theorem fourier_neg {n : ℤ} {x : AddCircle T} : fourier (-n) x = conj (fourier n x) := by
  induction x using QuotientAddGroup.induction_on
  simp_rw [fourier_apply, toCircle]
  rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul]
  simp_rw [Function.Periodic.lift_coe, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg,
    neg_smul, mul_neg]

@[simp]
theorem fourier_neg' {n : ℤ} {x : AddCircle T} : @toCircle T (-(n • x)) = conj (fourier n x) := by
  rw [← neg_smul, ← fourier_apply]; exact fourier_neg

-- simp normal form is `fourier_add'`
theorem fourier_add {m n : ℤ} {x : AddCircle T} :
    fourier (m + n) x = fourier m x * fourier n x := by
  simp_rw [fourier_apply, add_zsmul, toCircle_add, Circle.coe_mul]

@[simp]
theorem fourier_add' {m n : ℤ} {x : AddCircle T} :
    toCircle ((m + n) • x :) = fourier m x * fourier n x := by
  rw [← fourier_apply]; exact fourier_add

theorem fourier_sub {m n : ℤ} {x : AddCircle T} :
    fourier (m - n) x = fourier m x * conj (fourier n x) := by
  rw [sub_eq_add_neg, fourier_add, fourier_neg]

theorem fourier_norm [Fact (0 < T)] (n : ℤ) : ‖@fourier T n‖ = 1 := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  have : ∀ x : AddCircle T, ‖fourier n x‖ = 1 := fun x => Circle.norm_coe _
  simp_rw [this]
  exact ciSup_const

set_option backward.isDefEq.respectTransparency false in
/-- For `n ≠ 0`, a translation by `T / 2 / n` negates the function `fourier n`. -/
theorem fourier_add_half_inv_index {n : ℤ} (hn : n ≠ 0) (hT : 0 < T) (x : AddCircle T) :
    @fourier T n (x + ↑(T / 2 / n)) = -fourier n x := by
  rw [fourier_apply, zsmul_add, ← QuotientAddGroup.mk_zsmul, toCircle_add,
    Metric.unitSphere.coe_mul]
  have : (@toCircle T (n • (T / 2 / n) : ℝ) : ℂ) = -1 := by
    rw [zsmul_eq_mul, toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
    convert Complex.exp_pi_mul_I
    field_simp
  rw [this]; simp

/-- The star subalgebra of `C(AddCircle T, ℂ)` generated by `fourier n` for `n ∈ ℤ` . -/
def fourierSubalgebra : StarSubalgebra ℂ C(AddCircle T, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range fourier)
  star_mem' := by
    change Algebra.adjoin ℂ (range (fourier (T := T))) ≤
      star (Algebra.adjoin ℂ (range (fourier (T := T))))
    refine adjoin_le ?_
    rintro - ⟨n, rfl⟩
    exact subset_adjoin ⟨-n, ext fun _ => fourier_neg⟩

/-- The star subalgebra of `C(AddCircle T, ℂ)` generated by `fourier n` for `n ∈ ℤ` is in fact the
linear span of these functions. -/
theorem fourierSubalgebra_coe :
    Subalgebra.toSubmodule (@fourierSubalgebra T).toSubalgebra = span ℂ (range (@fourier T)) := by
  apply adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_ hx
  · ext1 z; exact fourier_zero
  · rintro - - - - ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, ?_⟩
    ext1 z
    exact fourier_add

/- a post-port refactor made `fourierSubalgebra` into a `StarSubalgebra`, and eliminated
`conjInvariantSubalgebra` entirely, making this lemma irrelevant. -/

variable [hT : Fact (0 < T)]

/-- The subalgebra of `C(AddCircle T, ℂ)` generated by `fourier n` for `n ∈ ℤ`
separates points. -/
theorem fourierSubalgebra_separatesPoints : (@fourierSubalgebra T).SeparatesPoints := by
  intro x y hxy
  refine ⟨_, ⟨fourier 1, subset_adjoin ⟨1, rfl⟩, rfl⟩, ?_⟩
  dsimp only; rw [fourier_one, fourier_one]
  contrapose hxy
  rw [Circle.coe_inj] at hxy
  exact injective_toCircle hT.elim.ne' hxy

/-- The subalgebra of `C(AddCircle T, ℂ)` generated by `fourier n` for `n ∈ ℤ` is dense. -/
theorem fourierSubalgebra_closure_eq_top : (@fourierSubalgebra T).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints fourierSubalgebra
    fourierSubalgebra_separatesPoints

/-- The linear span of the monomials `fourier n` is dense in `C(AddCircle T, ℂ)`. -/
theorem span_fourier_closure_eq_top : (span ℂ (range <| @fourier T)).topologicalClosure = ⊤ := by
  rw [← fourierSubalgebra_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    fourierSubalgebra_closure_eq_top

/-- The family of monomials `fourier n`, parametrized by `n : ℤ` and considered as
elements of the `Lp` space of functions `AddCircle T → ℂ`. -/
abbrev fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) : Lp ℂ p (@haarAddCircle T hT) :=
  toLp (E := ℂ) p haarAddCircle ℂ (fourier n)

theorem coeFn_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    @fourierLp T hT p _ n =ᵐ[haarAddCircle] fourier n :=
  coeFn_toLp haarAddCircle (fourier n)

/-- For each `1 ≤ p < ∞`, the linear span of the monomials `fourier n` is dense in
`Lp ℂ p haarAddCircle`. -/
theorem span_fourierLp_closure_eq_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (span ℂ (range (@fourierLp T _ p _))).topologicalClosure = ⊤ := by
  convert!
    (ContinuousMap.toLp_denseRange ℂ (@haarAddCircle T hT) ℂ hp).topologicalClosure_map_submodule
      span_fourier_closure_eq_top
  rw [map_span]
  unfold fourierLp
  rw [range_comp']
  simp

/-- The monomials `fourier n` are an orthonormal set with respect to normalised Haar measure. -/
theorem orthonormal_fourier : Orthonormal ℂ (@fourierLp T _ 2 _) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [ContinuousMap.inner_toLp (@haarAddCircle T hT) (fourier i) (fourier j)]
  simp_rw [← fourier_neg, ← fourier_add]
  split_ifs with h
  · simp [h]
  have hij : j + -i ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm h)
  -- faster than `exact`
  convert
    integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
      (fourier_add_half_inv_index hij hT.elim)

end Monomials

section ScopeHT

-- everything from here on needs `0 < T`
variable [hT : Fact (0 < T)]

section fourierCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `n`-th Fourier coefficient of a function `AddCircle T → E`, for `E` a complete normed
`ℂ`-vector space, defined as the integral over `AddCircle T` of `fourier (-n) t • f t`. -/
def fourierCoeff (f : AddCircle T → E) (n : ℤ) : E :=
  ∫ t : AddCircle T, fourier (-n) t • f t ∂haarAddCircle

/-- Fourier coefficients are unchanged by rescaling the period and pulling back the function. -/
theorem fourierCoeff_comp_equivAddCircle {p q : ℝ} [hp : Fact (0 < p)] [hq : Fact (0 < q)]
    (f : AddCircle q → E) (n : ℤ) :
    fourierCoeff (f ∘ equivAddCircle p q hp.out.ne' hq.out.ne') n = fourierCoeff f n := by
  rw [fourierCoeff, fourierCoeff]
  let e := homeomorphAddCircle p q hp.out.ne' hq.out.ne'
  have hpres : MeasurePreserving e (@haarAddCircle p hp) (@haarAddCircle q hq) :=
    measurePreserving_equivAddCircle
  rw [← hpres.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change fourier (-n) x • f (e x) = fourier (-n) (e x) • f (e x)
    rw [show fourier (-n) (e x) = fourier (-n) x from
      fourier_equivAddCircle hp.out.ne' hq.out.ne' (-n) x]

/-- The Fourier coefficients of a function on `AddCircle T` can be computed as an integral
over `[a, a + T]`, for any real `a`. -/
theorem fourierCoeff_eq_intervalIntegral (f : AddCircle T → E) (n : ℤ) (a : ℝ) :
    fourierCoeff f n = (1 / T) • ∫ x in a..a + T, @fourier T (-n) x • f x := by
  have : ∀ x : ℝ, @fourier T (-n) x • f x = (fun z : AddCircle T => @fourier T (-n) z • f z) x := by
    intro x; rfl
  simp_rw +singlePass [this]
  rw [fourierCoeff, AddCircle.intervalIntegral_preimage T a (fun z => _ • _),
    volume_eq_smul_haarAddCircle, integral_smul_measure, ENNReal.toReal_ofReal hT.out.le,
    ← smul_assoc, smul_eq_mul, one_div_mul_cancel hT.out.ne', one_smul]

theorem _root_.MeasureTheory.Integrable.fourier_smul {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (n : ℤ) :
    Integrable (fun t ↦ fourier n t • f t) haarAddCircle := by
  apply hf.bdd_smul 1
  · exact (map_continuous (fourier n)).aestronglyMeasurable
  · apply ae_of_all; intro t
    rw [fourier_apply, Circle.norm_coe]

theorem fourierCoeff_add {f g : AddCircle T → E} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) :
    fourierCoeff (f + g) = fourierCoeff f + fourierCoeff g := by
  ext x
  simpa [fourierCoeff, -fourier_apply] using integral_add (hf.fourier_smul _) (hg.fourier_smul _)

theorem fourierCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → AddCircle T → E)
    (hf : ∀ i ∈ s, Integrable (f i) haarAddCircle) :
    fourierCoeff (∑ i ∈ s, f i) = ∑ i ∈ s, fourierCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp [fourierCoeff]
  | insert a s ha iha =>
      obtain ⟨hf₁, hf₂⟩ := by simpa using hf
      rw [s.sum_insert ha, s.sum_insert ha,
        fourierCoeff_add hf₁ (integrable_finsetSum' s hf₂), iha hf₂]

theorem fourierCoeff_const_smul (f : AddCircle T → E) (c : ℂ) (n : ℤ) :
    fourierCoeff (c • f :) n = c • fourierCoeff f n := by
  simp_rw [fourierCoeff, Pi.smul_apply, ← smul_assoc, smul_eq_mul, mul_comm, ← smul_eq_mul,
    smul_assoc, integral_smul]

theorem fourierCoeff_const_mul (f : AddCircle T → ℂ) (c : ℂ) (n : ℤ) :
    fourierCoeff (fun x => c * f x) n = c * fourierCoeff f n :=
  fourierCoeff_const_smul f c n

lemma fourierCoeff_congr_ae {f g : AddCircle T → E}
    (h : f =ᵐ[haarAddCircle] g) : fourierCoeff f = fourierCoeff g :=
  funext fun _ ↦ integral_congr_ae <| .smul (.refl _ _) h

/-- For a function on `ℝ`, the Fourier coefficients of `f` on `[a, b]` are defined as the
Fourier coefficients of the unique periodic function agreeing with `f` on `Ioc a b`. -/
def fourierCoeffOn {a b : ℝ} (hab : a < b) (f : ℝ → E) (n : ℤ) : E :=
  haveI := Fact.mk (by linarith : 0 < b - a)
  fourierCoeff (AddCircle.liftIoc (b - a) a f) n

theorem fourierCoeffOn_eq_integral {a b : ℝ} (f : ℝ → E) (n : ℤ) (hab : a < b) :
    fourierCoeffOn hab f n =
      (1 / (b - a)) • ∫ x in a..b, fourier (-n) (x : AddCircle (b - a)) • f x := by
  have := Fact.mk (by linarith : 0 < b - a)
  rw [fourierCoeffOn, fourierCoeff_eq_intervalIntegral _ _ a, add_sub, add_sub_cancel_left]
  congr 1
  simp_rw [intervalIntegral.integral_of_le hab.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  rw [liftIoc_coe_apply]
  rwa [add_sub, add_sub_cancel_left]

theorem fourierCoeffOn_const_smul {a b : ℝ} (f : ℝ → E) (c : ℂ) (n : ℤ) (hab : a < b) :
    fourierCoeffOn hab (c • f) n = c • fourierCoeffOn hab f n := by
  have := Fact.mk (by linarith : 0 < b - a)
  apply fourierCoeff_const_smul

theorem fourierCoeffOn_const_mul {a b : ℝ} (f : ℝ → ℂ) (c : ℂ) (n : ℤ) (hab : a < b) :
    fourierCoeffOn hab (fun x => c * f x) n = c * fourierCoeffOn hab f n :=
  fourierCoeffOn_const_smul _ _ _ _

lemma fourierCoeffOn_congr_ae {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioc a b)] g) :
    fourierCoeffOn hab f = fourierCoeffOn hab g := by
  ext n
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  congr! 1
  apply intervalIntegral.integral_congr_ae_restrict
  simp only [uIoc_of_le hab.le]
  filter_upwards [h] with x hx
  rw [hx]

theorem fourierCoeff_liftIoc_eq {a : ℝ} (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeff (AddCircle.liftIoc T a f) n =
    fourierCoeffOn (lt_add_of_pos_right a hT.out) f n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral, add_sub_cancel_left a T]
  · congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [liftIoc_coe_apply]
    rwa [uIoc_of_le (lt_add_of_pos_right a hT.out).le] at hx

theorem fourierCoeff_liftIco_eq {a : ℝ} (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeff (AddCircle.liftIco T a f) n =
    fourierCoeffOn (lt_add_of_pos_right a hT.out) f n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ a, add_sub_cancel_left a T]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le (le_add_of_nonneg_right hT.out.le) fun x hx => ?_
  rw [liftIco_coe_apply (Ioo_subset_Ico_self hx)]

end fourierCoeff

section FourierL2

/-- We define `fourierBasis` to be a `ℤ`-indexed Hilbert basis for `Lp ℂ 2 haarAddCircle`,
which by definition is an isometric isomorphism from `Lp ℂ 2 haarAddCircle` to `ℓ²(ℤ, ℂ)`. -/
def fourierBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 <| @haarAddCircle T hT) :=
  HilbertBasis.mk orthonormal_fourier (span_fourierLp_closure_eq_top (by simp)).ge

/-- The elements of the Hilbert basis `fourierBasis` are the functions `fourierLp 2`, i.e. the
monomials `fourier n` on the circle considered as elements of `L²`. -/
@[simp]
theorem coe_fourierBasis : ⇑(@fourierBasis T hT) = @fourierLp T hT 2 _ :=
  HilbertBasis.coe_mk _ _

/-- Under the isometric isomorphism `fourierBasis` from `Lp ℂ 2 haarAddCircle` to `ℓ²(ℤ, ℂ)`, the
`i`-th coefficient is `fourierCoeff f i`, i.e., the integral over `AddCircle T` of
`fun t => fourier (-i) t * f t` with respect to the Haar measure of total mass 1. -/
theorem fourierBasis_repr (f : Lp ℂ 2 <| @haarAddCircle T hT) (i : ℤ) :
    fourierBasis.repr f i = fourierCoeff f i := by
  trans ∫ t : AddCircle T, conj ((@fourierLp T hT 2 _ i : AddCircle T → ℂ) t) * f t ∂haarAddCircle
  · rw [fourierBasis.repr_apply_apply f i, MeasureTheory.L2.inner_def, coe_fourierBasis]
    simp only [RCLike.inner_apply']
  · apply integral_congr_ae
    filter_upwards [coeFn_fourierLp 2 i] with _ ht
    rw [ht, ← fourier_neg, smul_eq_mul]

/-- The Fourier series of an `L2` function `f` sums to `f`, in the `L²` space of `AddCircle T`. -/
theorem hasSum_fourier_series_L2 (f : Lp ℂ 2 <| @haarAddCircle T hT) :
    HasSum (fun i => fourierCoeff f i • fourierLp 2 i) f := by
  simp_rw [← fourierBasis_repr]; rw [← coe_fourierBasis]
  exact HilbertBasis.hasSum_repr fourierBasis f

/-- *Parseval's identity*: for an `L²` function `f` on `AddCircle T`, the sum of the squared
norms of the Fourier coefficients equals the `L²` norm of `f`. -/
theorem hasSum_sq_fourierCoeff (f : Lp ℂ 2 <| @haarAddCircle T hT) :
    HasSum (fun i => ‖fourierCoeff f i‖ ^ 2) (∫ t : AddCircle T, ‖f t‖ ^ 2 ∂haarAddCircle) := by
  simp_rw [← fourierBasis_repr]
  have H₁ : HasSum (fun i => ‖fourierBasis.repr f i‖ ^ 2) (‖fourierBasis.repr f‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr f)
    simp
  have H₂ : ‖fourierBasis.repr f‖ ^ 2 = ‖f‖ ^ 2 := by simp
  have H₃ := congr(RCLike.re $(@L2.inner_def (AddCircle T) ℂ ℂ _ _ _ _ _ f f))
  rw [← integral_re] at H₃
  · simp only [← norm_sq_eq_re_inner] at H₃
    rwa [H₂, H₃] at H₁
  · exact L2.integrable_inner f f

theorem tsum_sq_fourierCoeff (f : Lp ℂ 2 <| @haarAddCircle T hT) :
    ∑' i : ℤ, ‖fourierCoeff f i‖ ^ 2 = ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂haarAddCircle :=
  (hasSum_sq_fourierCoeff _).tsum_eq

/-- *Parseval's identity*: for a function `f` which is square integrable on `(a,b]`,
the sum of the squared norms of the Fourier coefficients equals the `L²` norm of `f`. -/
theorem hasSum_sq_fourierCoeffOn
    {a b : ℝ} {f : ℝ → ℂ} (hab : a < b) (hL2 : MemLp f 2 (volume.restrict (Ioc a b))) :
    HasSum (fun i => ‖fourierCoeffOn hab f i‖ ^ 2) ((b - a)⁻¹ • ∫ x in a..b, ‖f x‖ ^ 2) := by
  have := Fact.mk (by linarith : 0 < b - a)
  rw [← add_sub_cancel a b] at hL2
  have h := hL2.memLp_liftIoc.haarAddCircle
  convert hasSum_sq_fourierCoeff h.toLp
  · simp [fourierCoeff_congr_ae h.coeFn_toLp, fourierCoeff_liftIoc_eq]
  · nth_rw 2 [← add_sub_cancel a b]
    rw [← AddCircle.integral_liftIoc_eq_intervalIntegral, ← Function.comp_def (f := (‖·‖ ^ 2))]
    simp only [liftIoc_comp_apply, ← AddCircle.integral_haarAddCircle]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    simp [hx]

theorem tsum_sq_fourierCoeffOn
    {a b : ℝ} {f : ℝ → ℂ} (hab : a < b) (hL2 : MemLp f 2 (volume.restrict (Ioc a b))) :
    ∑' (i : ℤ), ‖fourierCoeffOn hab f i‖ ^ 2 = (b - a)⁻¹ • ∫ x in a..b, ‖f x‖ ^ 2 :=
  (hasSum_sq_fourierCoeffOn _ hL2).tsum_eq

end FourierL2

section Convergence

variable (f : C(AddCircle T, ℂ))

theorem fourierCoeff_toLp (n : ℤ) :
    fourierCoeff (toLp (E := ℂ) 2 haarAddCircle ℂ f) n = fourierCoeff f n :=
  integral_congr_ae (Filter.EventuallyEq.mul (Filter.Eventually.of_forall (by tauto))
    (ContinuousMap.coeFn_toAEEqFun haarAddCircle f))

variable {f}

/-- If the sequence of Fourier coefficients of `f` is summable, then the Fourier series converges
uniformly to `f`. -/
theorem hasSum_fourier_series_of_summable (h : Summable (fourierCoeff f)) :
    HasSum (fun i => fourierCoeff f i • fourier i) f := by
  have sum_L2 := hasSum_fourier_series_L2 (toLp (E := ℂ) 2 haarAddCircle ℂ f)
  simp_rw [fourierCoeff_toLp] at sum_L2
  refine ContinuousMap.hasSum_of_hasSum_Lp (.of_norm ?_) sum_L2
  simp_rw [norm_smul, fourier_norm, mul_one]
  exact h.norm

/-- If the sequence of Fourier coefficients of `f` is summable, then the Fourier series of `f`
converges everywhere pointwise to `f`. -/
theorem hasSum_fourier_series_apply_of_summable (h : Summable (fourierCoeff f))
    (x : AddCircle T) : HasSum (fun i => fourierCoeff f i • fourier i x) (f x) := by
  exact (ContinuousMap.evalCLM ℂ x).hasSum (hasSum_fourier_series_of_summable h)

end Convergence

end ScopeHT

section computations

theorem fourierCoeff_fourier {T : ℝ} [hT : Fact (0 < T)] (n : ℤ) :
    fourierCoeff (T := T) (fourier n) = Pi.single n 1 := by
  ext m
  rw [← fourierCoeff_congr_ae (coeFn_fourierLp 2 n), ← fourierBasis_repr,
    HilbertBasis.repr_apply_apply, coe_fourierBasis]
  obtain (rfl | hmn) := eq_or_ne m n
  · rw [inner_self_eq_norm_sq_to_K, (orthonormal_fourier (hT := hT)).1 m]; simp
  · rw [(orthonormal_fourier (hT := hT)).2 hmn]; simp [hmn]

end computations

section deriv

open Complex intervalIntegral

open scoped Interval

variable (T)

theorem hasDerivAt_fourier (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => fourier n (y : AddCircle T))
      (2 * π * I * n / T * fourier n (x : AddCircle T)) x := by
  simp_rw [fourier_coe_apply]
  refine (?_ : HasDerivAt (fun y => exp (2 * π * I * n * y / T)) _ _).comp_ofReal
  rw [(fun α β => by ring : ∀ α β : ℂ, α * exp β = exp β * α)]
  refine (hasDerivAt_exp _).comp (x : ℂ) ?_
  convert hasDerivAt_mul_const (2 * ↑π * I * ↑n / T) using 1
  ext1 y; ring

@[fun_prop]
theorem differentiableAt_fourier (n : ℤ) (x : ℝ) :
    DifferentiableAt ℝ (fun x : ℝ ↦ fourier n (x : AddCircle T)) x :=
  (hasDerivAt_fourier T n x).differentiableAt

@[fun_prop]
theorem differentiable_fourier (n : ℤ) :
    Differentiable ℝ (fun x : ℝ ↦ fourier n (x : AddCircle T)) :=
  differentiableAt_fourier T n

theorem hasDerivAt_fourier_neg (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => fourier (-n) (y : AddCircle T))
      (-2 * π * I * n / T * fourier (-n) (x : AddCircle T)) x := by
  simpa using hasDerivAt_fourier T (-n) x

variable {T}

theorem hasDerivAt_div_mul_fourier_neg (hT : Fact (0 < T)) {n : ℤ} (hn : n ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (T : ℂ) / (-2 * π * I * n) * fourier (-n) (y : AddCircle T))
      (fourier (-n) (x : AddCircle T)) x := by
  convert (hasDerivAt_fourier_neg T n x).div_const (-2 * π * I * n / T) using 1
  · ext1 y; rw [div_div_eq_mul_div]; ring
  · simp [mul_div_cancel_left₀, hn, (Fact.out : 0 < T).ne', Real.pi_pos.ne']

/-- Express Fourier coefficients of `f` on an interval in terms of those of its derivative. -/
theorem fourierCoeffOn_of_hasDeriv_right {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    {n : ℤ} (hn : n ≠ 0)
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x, x ∈ Ioo (min a b) (max a b) → HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    fourierCoeffOn hab f n = 1 / (-2 * π * I * n) *
      (fourier (-n) (a : AddCircle (b - a)) * (f b - f a) - (b - a) * fourierCoeffOn hab f' n) := by
  rw [← ofReal_sub]
  have hT : Fact (0 < b - a) := ⟨by linarith⟩
  simp_rw [fourierCoeffOn_eq_integral, smul_eq_mul, real_smul, ofReal_div, ofReal_one]
  conv => pattern (occs := 1 2 3) fourier _ _ * _ <;> (rw [mul_comm])
  rw [integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hf
    (fun x _ ↦ hasDerivAt_div_mul_fourier_neg hT hn x |>.continuousAt |>.continuousWithinAt) hff'
    (fun x _ ↦ hasDerivAt_div_mul_fourier_neg hT hn x |>.hasDerivWithinAt) hf'
    (((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).intervalIntegrable _ _)]
  have : ∀ u v w : ℂ, u * ((b - a : ℝ) / v * w) = (b - a : ℝ) / v * (u * w) := by intros; ring
  conv in intervalIntegral _ _ _ _ => enter [1, _]; rw [this]
  rw [(by ring : ((b - a : ℝ) : ℂ) / (-2 * π * I * n) = ((b - a : ℝ) : ℂ) * (1 / (-2 * π * I * n)))]
  have s2 : (b : AddCircle (b - a)) = (a : AddCircle (b - a)) := by
    simpa using coe_add_period (b - a) a
  rw [s2, intervalIntegral.integral_const_mul, ← sub_mul, mul_sub, mul_sub]
  congr 1
  · conv_lhs => rw [mul_comm, mul_div, mul_one]
    rw [div_eq_iff (ofReal_ne_zero.mpr hT.out.ne')]
    ring
  · ring

/-- Express Fourier coefficients of `f` on an interval in terms of those of its derivative. -/
theorem fourierCoeffOn_of_hasDerivAt_Ioo {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    {n : ℤ} (hn : n ≠ 0)
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x, x ∈ Ioo (min a b) (max a b) → HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    fourierCoeffOn hab f n = 1 / (-2 * π * I * n) *
      (fourier (-n) (a : AddCircle (b - a)) * (f b - f a) - (b - a) * fourierCoeffOn hab f' n) :=
  fourierCoeffOn_of_hasDeriv_right hab hn hf (fun x hx ↦ hff' x hx |>.hasDerivWithinAt) hf'

/-- Express Fourier coefficients of `f` on an interval in terms of those of its derivative. -/
theorem fourierCoeffOn_of_hasDerivAt {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ x, x ∈ [[a, b]] → HasDerivAt f (f' x) x) (hf' : IntervalIntegrable f' volume a b) :
    fourierCoeffOn hab f n = 1 / (-2 * π * I * n) *
      (fourier (-n) (a : AddCircle (b - a)) * (f b - f a) - (b - a) * fourierCoeffOn hab f' n) :=
  fourierCoeffOn_of_hasDerivAt_Ioo hab hn
    (fun x hx ↦ hf x hx |>.continuousAt.continuousWithinAt)
    (fun x hx ↦ hf x <| mem_Icc_of_Ioo hx)
    hf'

end deriv

section extract

variable [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem fourierCoeff_const [CompleteSpace E] (c : E) :
    fourierCoeff (fun _ : AddCircle T ↦ c) = Pi.single 0 c := by
  ext n
  calc
    _ = fourierCoeff (fourier 0 : AddCircle T → ℂ) n • c := by
      simp [fourierCoeff, integral_smul_const]
    _ = _ := by
      simpa [fourierCoeff_fourier] using Pi.single_apply_smul c 0 n

theorem fourierCoeff_eq_of_hasSum_of_summable_norm [CompleteSpace E] {f : AddCircle T → E}
    {c : ℤ → E} (h : ∀ x, HasSum (fun i ↦ fourier i x • c i) (f x)) (hnorm : Summable (‖c ·‖)) :
    fourierCoeff f = c := by
  ext n
  calc
    _ = ∫ t : AddCircle T, fourier (-n) t • (∑' i, fourier i t • c i) ∂haarAddCircle := by
      simp_rw [fourierCoeff, fun x ↦ (h x).tsum_eq]
    _ = ∫ t : AddCircle T, ∑' i, fourier (-n) t • fourier i t • c i ∂haarAddCircle := by
      simp_rw [tsum_const_smul'']
    _ = ∑' i, ∫ t : AddCircle T, fourier (-n) t • fourier i t • c i ∂haarAddCircle := by
      refine integral_tsum_of_summable_integral_norm ?_ ?_ |>.symm
      · exact fun _ ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
      · simpa [norm_smul] using hnorm
    _ = ∑' i, fourierCoeff (fun _ ↦ 1 : AddCircle T → ℂ) (n - i) • c i := by
      simp_rw [fourierCoeff, ← integral_smul_const, neg_sub, sub_eq_add_neg, fourier_add, smul_smul,
        smul_eq_mul, mul_one, mul_comm (fourier (-n) _)]
    _ = c n := by
      simp [fourierCoeff_const, Pi.single_apply, sub_eq_zero, tsum_ite_eq']

theorem fourierCoeff_eq_of_hasSum [FiniteDimensional ℝ E] {f : AddCircle T → E} {c : ℤ → E}
    (h : ∀ x, HasSum (fun i ↦ fourier i x • c i) (f x)) :
    fourierCoeff f = c :=
  fourierCoeff_eq_of_hasSum_of_summable_norm h (by simpa using (h 0).summable.norm)

theorem fourierCoeff_tsum_fourier_smul [CompleteSpace E] {c : ℤ → E} (h : Summable (‖c ·‖)) :
    fourierCoeff (fun x : AddCircle T ↦ ∑' i, fourier i x • c i) = c := by
  refine fourierCoeff_eq_of_hasSum_of_summable_norm ?_ h
  exact fun _ ↦ (Summable.of_norm (by simpa [norm_smul] using h)).hasSum

end extract

end AddCircle

@[deprecated (since := "2026-11-03")] alias fourier := AddCircle.fourier
@[deprecated (since := "2026-11-03")] alias fourier_apply := AddCircle.fourier_apply
@[deprecated (since := "2026-11-03")] alias fourier_coe_apply := AddCircle.fourier_coe_apply
@[deprecated (since := "2026-11-03")] alias fourier_coe_apply' := AddCircle.fourier_coe_apply'
@[deprecated (since := "2026-11-03")] alias fourier_zero := AddCircle.fourier_zero
@[deprecated (since := "2026-11-03")] alias fourier_zero' := AddCircle.fourier_zero'
@[deprecated (since := "2026-11-03")] alias fourier_eval_zero := AddCircle.fourier_eval_zero
@[deprecated (since := "2026-11-03")] alias fourier_one := AddCircle.fourier_one
@[deprecated (since := "2026-11-03")] alias fourier_neg := AddCircle.fourier_neg
@[deprecated (since := "2026-11-03")] alias fourier_neg' := AddCircle.fourier_neg'
@[deprecated (since := "2026-11-03")] alias fourier_add := AddCircle.fourier_add
@[deprecated (since := "2026-11-03")] alias fourier_add' := AddCircle.fourier_add'
@[deprecated (since := "2026-11-03")] alias fourier_norm := AddCircle.fourier_norm
@[deprecated (since := "2026-11-03")]
alias fourier_add_half_inv_index := AddCircle.fourier_add_half_inv_index
@[deprecated (since := "2026-11-03")] alias fourierSubalgebra := AddCircle.fourierSubalgebra
@[deprecated (since := "2026-11-03")] alias fourierSubalgebra_coe := AddCircle.fourierSubalgebra_coe
@[deprecated (since := "2026-11-03")]
alias fourierSubalgebra_separatesPoints := AddCircle.fourierSubalgebra_separatesPoints
@[deprecated (since := "2026-11-03")]
alias fourierSubalgebra_closure_eq_top := AddCircle.fourierSubalgebra_closure_eq_top
@[deprecated (since := "2026-11-03")]
alias span_fourier_closure_eq_top := AddCircle.span_fourier_closure_eq_top
@[deprecated (since := "2026-11-03")] alias fourierLp := AddCircle.fourierLp
@[deprecated (since := "2026-11-03")] alias coeFn_fourierLp := AddCircle.coeFn_fourierLp
@[deprecated (since := "2026-11-03")]
alias span_fourierLp_closure_eq_top := AddCircle.span_fourierLp_closure_eq_top
@[deprecated (since := "2026-11-03")] alias orthonormal_fourier := AddCircle.orthonormal_fourier
@[deprecated (since := "2026-11-03")] alias fourierCoeff := AddCircle.fourierCoeff
@[deprecated (since := "2026-11-03")]
alias fourierCoeff_eq_intervalIntegral := AddCircle.fourierCoeff_eq_intervalIntegral
@[deprecated (since := "2026-11-03")] alias fourierCoeff.add := AddCircle.fourierCoeff_add
@[deprecated (since := "2026-11-03")] alias fourierCoeff.sum := AddCircle.fourierCoeff_sum
@[deprecated (since := "2026-11-03")]
alias fourierCoeff.const_smul := AddCircle.fourierCoeff_const_smul
@[deprecated (since := "2026-11-03")]
alias fourierCoeff.const_mul := AddCircle.fourierCoeff_const_mul
@[deprecated (since := "2026-11-03")] alias fourierCoeff_congr_ae := AddCircle.fourierCoeff_congr_ae
@[deprecated (since := "2026-11-03")] alias fourierCoeffOn := AddCircle.fourierCoeffOn
@[deprecated (since := "2026-11-03")]
alias fourierCoeffOn_eq_integral := AddCircle.fourierCoeffOn_eq_integral
@[deprecated (since := "2026-11-03")]
alias fourierCoeffOn.const_smul := AddCircle.fourierCoeffOn_const_smul
@[deprecated (since := "2026-11-03")]
alias fourierCoeffOn.const_mul := AddCircle.fourierCoeffOn_const_mul
@[deprecated (since := "2026-11-03")]
alias fourierCoeffOn_congr_ae := AddCircle.fourierCoeffOn_congr_ae
@[deprecated (since := "2026-11-03")]
alias fourierCoeff_liftIoc_eq := AddCircle.fourierCoeff_liftIoc_eq
@[deprecated (since := "2026-11-03")]
alias fourierCoeff_liftIco_eq := AddCircle.fourierCoeff_liftIco_eq
@[deprecated (since := "2026-11-03")] alias fourierBasis := AddCircle.fourierBasis
@[deprecated (since := "2026-11-03")] alias coe_fourierBasis := AddCircle.coe_fourierBasis
@[deprecated (since := "2026-11-03")] alias fourierBasis_repr := AddCircle.fourierBasis_repr
@[deprecated (since := "2026-11-03")]
alias hasSum_fourier_series_L2 := AddCircle.hasSum_fourier_series_L2
@[deprecated (since := "2026-11-03")]
alias hasSum_sq_fourierCoeff := AddCircle.hasSum_sq_fourierCoeff
@[deprecated (since := "2026-11-03")] alias tsum_sq_fourierCoeff := AddCircle.tsum_sq_fourierCoeff
@[deprecated (since := "2026-11-03")]
alias hasSum_sq_fourierCoeffOn := AddCircle.hasSum_sq_fourierCoeffOn
@[deprecated (since := "2026-11-03")]
alias tsum_sq_fourierCoeffOn := AddCircle.tsum_sq_fourierCoeffOn
@[deprecated (since := "2026-11-03")] alias fourierCoeff_toLp := AddCircle.fourierCoeff_toLp
@[deprecated (since := "2026-11-03")]
alias hasSum_fourier_series_of_summable := AddCircle.hasSum_fourier_series_of_summable
@[deprecated (since := "2026-11-03")]
alias has_pointwise_sum_fourier_series_of_summable :=
  AddCircle.hasSum_fourier_series_apply_of_summable
@[deprecated (since := "2026-11-03")] alias fourierCoeff_fourier := AddCircle.fourierCoeff_fourier
@[deprecated (since := "2026-11-03")] alias hasDerivAt_fourier := AddCircle.hasDerivAt_fourier
@[deprecated (since := "2026-11-03")]
alias differentiableAt_fourier := AddCircle.differentiableAt_fourier
@[deprecated (since := "2026-11-03")]
alias differentiable_fourier := AddCircle.differentiable_fourier
@[deprecated (since := "2026-11-03")]
alias hasDerivAt_fourier_neg := AddCircle.hasDerivAt_fourier_neg
@[deprecated (since := "2026-11-03")]
alias has_antideriv_at_fourier_neg := AddCircle.hasDerivAt_div_mul_fourier_neg
@[deprecated (since := "2026-11-03")]
alias fourierCoeffOn_of_hasDeriv_right := AddCircle.fourierCoeffOn_of_hasDeriv_right
@[deprecated (since := "2026-11-03")]
alias fourierCoeffOn_of_hasDerivAt_Ioo := AddCircle.fourierCoeffOn_of_hasDerivAt_Ioo
@[deprecated (since := "2026-11-03")]
alias fourierCoeffOn_of_hasDerivAt := AddCircle.fourierCoeffOn_of_hasDerivAt
@[deprecated (since := "2026-11-03")] alias fourierCoeff_const := AddCircle.fourierCoeff_const
@[deprecated (since := "2026-11-03")]
alias fourierCoeff_eq_of_hasSum_of_summable_norm :=
  AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm
@[deprecated (since := "2026-11-03")]
alias fourierCoeff_eq_of_hasSum := AddCircle.fourierCoeff_eq_of_hasSum
@[deprecated (since := "2026-11-03")]
alias fourierCoeff_tsum_fourier_smul := AddCircle.fourierCoeff_tsum_fourier_smul
