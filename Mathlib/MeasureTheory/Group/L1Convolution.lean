/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The convolution algebra `L¹(G)`

Let `G` be a locally compact additive group with a Haar measure `μ`. We define the type synonym
`MeasureTheory.L1Conv 𝕜 μ` of `L¹(G) = Lp 𝕜 1 μ`, and make it a non-unital normed ring under
convolution `(f * g)(x) = ∫ f(y) g(-y + x) dμ(y)`, commutative if `G` is. If `G` is commutative,
it is moreover a normed `⋆`-ring under the involution `f⋆(x) = conj (f (-x))`.

## Main definitions and results

* `MeasureTheory.L1Conv 𝕜 μ`: the type synonym of `Lp 𝕜 1 μ` whose multiplication is convolution.
  `L1Conv.toConv` and `L1Conv.ofConv` convert between the two.
* `MeasureTheory.L1Conv.instNonUnitalNormedRing`: `L¹(G)` is a non-unital normed ring under
  convolution.
* `MeasureTheory.L1Conv.coeFn_mul_of_hasCompactSupport`: on continuous functions with compact
  support, the product is `MeasureTheory.convolution`.
* `MeasureTheory.L1Conv.coeFn_mul`: if `G` is second countable, the product is
  `MeasureTheory.convolution` almost everywhere.
* `MeasureTheory.L1Conv.instNonUnitalNormedCommRing`: `L¹(G)` is commutative if `G` is.
* `MeasureTheory.L1Conv.coeFn_star`: the involution is `f⋆(x) = conj (f (-x))` almost everywhere.
  It is isometric and conjugate-linear whenever `μ` is invariant under negation.
* `MeasureTheory.L1Conv.instStarRing`: `L¹(G)` is a `⋆`-ring if `G` is commutative.

## Implementation notes

We use a type synonym since `Lp 𝕜 1 μ` already has a pointwise `Star`, which is not the involution
`f ↦ (x ↦ conj (f (-x)))` of the convolution algebra.

The product is the `Lp 𝕜 1 μ`-valued Bochner integral `∫ y, f y • τ_y g ∂μ` of the translates
`τ_y g = (x ↦ g (-y + x))` of `g`, rather than `MeasureTheory.convolution`.

## TODO

* The multiplicative version, including the involution `f ↦ (x ↦ Δ(x⁻¹) conj (f x⁻¹))` for
  non-unimodular groups, where `Δ` is `MeasureTheory.Measure.modularCharacter`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal Convolution ComplexConjugate

namespace MeasureTheory

/-- The type synonym of `L¹(G) = Lp 𝕜 1 μ` whose multiplication is the convolution with respect to
`μ`. Use `L1Conv.toConv` and `L1Conv.ofConv` to convert between `Lp 𝕜 1 μ` and `L1Conv 𝕜 μ`. -/
structure L1Conv (𝕜 : Type*) [NormedAddCommGroup 𝕜] {G : Type*} [MeasurableSpace G]
    (μ : Measure G) where
  /-- Converts an element of `Lp 𝕜 1 μ` to `L1Conv 𝕜 μ`. -/ toConv ::
  /-- Converts an element of `L1Conv 𝕜 μ` back to `Lp 𝕜 1 μ`. -/ ofConv : Lp 𝕜 1 μ

namespace L1Conv

open Lean.PrettyPrinter.Delaborator in
/-- This prevents `toConv f` being printed as `{ ofConv := f }` by `delabStructureInstance`. -/
@[app_delab toConv]
meta def delabToConv : Delab := delabApp

/-! ### The normed space structure -/

section Basic

variable {R 𝕜 G : Type*} [NormedAddCommGroup 𝕜] [MeasurableSpace G] {μ : Measure G}

theorem ofConv_toConv (f : Lp 𝕜 1 μ) : ofConv (toConv f) = f :=
  rfl

@[simp]
theorem toConv_ofConv (f : L1Conv 𝕜 μ) : toConv (ofConv f) = f :=
  rfl

theorem ofConv_injective : Function.Injective (ofConv : L1Conv 𝕜 μ → Lp 𝕜 1 μ) :=
  Function.LeftInverse.injective toConv_ofConv

theorem ofConv_surjective : Function.Surjective (ofConv : L1Conv 𝕜 μ → Lp 𝕜 1 μ) :=
  Function.RightInverse.surjective ofConv_toConv

@[ext]
protected theorem ext {f g : L1Conv 𝕜 μ} (h : ofConv f = ofConv g) : f = g :=
  ofConv_injective h

noncomputable instance : CoeFun (L1Conv 𝕜 μ) fun _ ↦ G → 𝕜 where
  coe f := ofConv f

variable (𝕜 μ) in
/-- `L1Conv.ofConv` and `L1Conv.toConv` as an equivalence. -/
protected def equiv : L1Conv 𝕜 μ ≃ Lp 𝕜 1 μ where
  toFun := ofConv
  invFun := toConv
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (L1Conv 𝕜 μ) :=
  fast_instance% (L1Conv.equiv 𝕜 μ).addCommGroup

@[simp] theorem ofConv_zero : ofConv (0 : L1Conv 𝕜 μ) = 0 := rfl
@[simp] theorem toConv_zero : toConv (0 : Lp 𝕜 1 μ) = 0 := rfl
@[simp] theorem ofConv_add (f g : L1Conv 𝕜 μ) : ofConv (f + g) = ofConv f + ofConv g := rfl
@[simp] theorem toConv_add (f g : Lp 𝕜 1 μ) : toConv (f + g) = toConv f + toConv g := rfl
@[simp] theorem ofConv_neg (f : L1Conv 𝕜 μ) : ofConv (-f) = -ofConv f := rfl
@[simp] theorem toConv_neg (f : Lp 𝕜 1 μ) : toConv (-f) = -toConv f := rfl
@[simp] theorem ofConv_sub (f g : L1Conv 𝕜 μ) : ofConv (f - g) = ofConv f - ofConv g := rfl
@[simp] theorem toConv_sub (f g : Lp 𝕜 1 μ) : toConv (f - g) = toConv f - toConv g := rfl

variable (𝕜 μ) in
/-- `L1Conv.ofConv` and `L1Conv.toConv` as an additive equivalence. -/
protected def addEquiv : L1Conv 𝕜 μ ≃+ Lp 𝕜 1 μ where
  __ := L1Conv.equiv 𝕜 μ
  map_add' _ _ := rfl

section Module

variable [Semiring R] [Module R (Lp 𝕜 1 μ)]

instance : Module R (L1Conv 𝕜 μ) :=
  fast_instance% (L1Conv.addEquiv 𝕜 μ).module R

@[simp] theorem ofConv_smul (c : R) (f : L1Conv 𝕜 μ) : ofConv (c • f) = c • ofConv f := rfl
@[simp] theorem toConv_smul (c : R) (f : Lp 𝕜 1 μ) : toConv (c • f) = c • toConv f := rfl

end Module

section DomAddAct

variable {M : Type*} [AddMonoid M] [AddAction M G] [VAddInvariantMeasure M G μ]
  [MeasurableConstVAdd M G]

/-- The action of `Mᵈᵃᵃ` on `L1Conv 𝕜 μ`, by translating the domain. -/
instance : AddAction Mᵈᵃᵃ (L1Conv 𝕜 μ) :=
  fast_instance% (L1Conv.equiv 𝕜 μ).addAction Mᵈᵃᵃ

@[simp] theorem ofConv_vadd (c : Mᵈᵃᵃ) (f : L1Conv 𝕜 μ) : ofConv (c +ᵥ f) = c +ᵥ ofConv f := rfl
@[simp] theorem toConv_vadd (c : Mᵈᵃᵃ) (f : Lp 𝕜 1 μ) : toConv (c +ᵥ f) = c +ᵥ toConv f := rfl

end DomAddAct

noncomputable instance : NormedAddCommGroup (L1Conv 𝕜 μ) :=
  NormedAddCommGroup.induced _ _
    { toFun := ofConv, map_zero' := rfl, map_add' := fun _ _ ↦ rfl : L1Conv 𝕜 μ →+ Lp 𝕜 1 μ }
    ofConv_injective

@[simp] theorem norm_ofConv (f : L1Conv 𝕜 μ) : ‖ofConv f‖ = ‖f‖ := rfl
@[simp] theorem norm_toConv (f : Lp 𝕜 1 μ) : ‖toConv f‖ = ‖f‖ := rfl

theorem isometry_ofConv : Isometry (ofConv : L1Conv 𝕜 μ → Lp 𝕜 1 μ) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

theorem isometry_toConv : Isometry (toConv : Lp 𝕜 1 μ → L1Conv 𝕜 μ) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

@[fun_prop]
theorem continuous_ofConv : Continuous (ofConv : L1Conv 𝕜 μ → Lp 𝕜 1 μ) :=
  isometry_ofConv.continuous

@[fun_prop]
theorem continuous_toConv : Continuous (toConv : Lp 𝕜 1 μ → L1Conv 𝕜 μ) :=
  isometry_toConv.continuous

instance [CompleteSpace 𝕜] : CompleteSpace (L1Conv 𝕜 μ) :=
  (isometry_ofConv.isUniformInducing.completeSpace_congr ofConv_surjective).2 inferInstance

instance [NormedField R] [NormedSpace R 𝕜] : NormedSpace R (L1Conv 𝕜 μ) where
  norm_smul_le c f := norm_smul_le c (ofConv f)

variable (R 𝕜 μ) in
/-- `L1Conv.ofConv` and `L1Conv.toConv` as a linear isometry equivalence. -/
def linearIsometryEquiv [Semiring R] [Module R (Lp 𝕜 1 μ)] : L1Conv 𝕜 μ ≃ₗᵢ[R] Lp 𝕜 1 μ where
  __ := L1Conv.addEquiv 𝕜 μ
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem linearIsometryEquiv_apply [Semiring R] [Module R (Lp 𝕜 1 μ)] (f : L1Conv 𝕜 μ) :
    linearIsometryEquiv R 𝕜 μ f = ofConv f :=
  rfl

@[simp]
theorem linearIsometryEquiv_symm_apply [Semiring R] [Module R (Lp 𝕜 1 μ)] (f : Lp 𝕜 1 μ) :
    (linearIsometryEquiv R 𝕜 μ).symm f = toConv f :=
  rfl

end Basic

end L1Conv

/-! ### Translates in `L¹(G)` -/

namespace L1

variable {G 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace G] [AddGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [LocallyCompactSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsAddHaarMeasure] [μ.Regular]

theorem continuous_translate (g : Lp 𝕜 1 μ) : Continuous fun y : G ↦ DomAddAct.mk (-y) +ᵥ g :=
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const

omit [LocallyCompactSpace G] [μ.Regular] in
theorem translate_smul (c : G) (a : 𝕜) (f : Lp 𝕜 1 μ) :
    DomAddAct.mk c +ᵥ a • f = a • (DomAddAct.mk c +ᵥ f) :=
  (Lp.compMeasurePreservingₗ 𝕜 _ _).map_smul a f

theorem integrable_smul_translate (f g : Lp 𝕜 1 μ) :
    Integrable (fun y ↦ f y • (DomAddAct.mk (-y) +ᵥ g)) μ := by
  refine ⟨?_, ((L1.integrable_coeFn f).norm.mul_const ‖g‖).hasFiniteIntegral.mono
    (.of_forall fun y ↦ by simp [norm_smul])⟩
  -- `f` is an a.e. limit of continuous functions with compact support.
  have (n : ℕ) : ∃ φ : G → 𝕜, HasCompactSupport φ ∧ eLpNorm (⇑f - φ) 1 μ ≤ (n : ℝ≥0∞)⁻¹ ∧
      Continuous φ ∧ MemLp φ 1 μ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top (by simp)
  choose φ hφ hfφ hφ' _ using this
  have : TendstoInMeasure μ φ atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le)
        fun n ↦ eLpNorm_sub_comm (φ n) f 1 μ ▸ hfφ n
  obtain ⟨ns, -, hns⟩ := this.exists_seq_tendsto_ae
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (hns.mono fun y hy ↦ hy.smul_const _)
  exact (((hφ' (ns n)).smul (continuous_translate g)).stronglyMeasurable_of_hasCompactSupport
    (hφ (ns n)).smul_right).aestronglyMeasurable

end L1

/-! ### The convolution product -/

namespace L1Conv

variable {G 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace G]

section AddGroup

variable [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]

/-- The convolution `(f * g)(x) = ∫ f(y) g(-y + x) dμ(y)` on `L¹(G)`, defined as the
`L¹(G)`-valued integral of the translates `x ↦ g (-y + x)` of `g` against `f`. -/
noncomputable instance : Mul (L1Conv 𝕜 μ) where
  mul f g := toConv (∫ y, f y • (DomAddAct.mk (-y) +ᵥ ofConv g) ∂μ)

theorem ofConv_mul (f g : L1Conv 𝕜 μ) :
    ofConv (f * g) = ∫ y, f y • (DomAddAct.mk (-y) +ᵥ ofConv g) ∂μ :=
  rfl

protected theorem norm_mul_le (f g : L1Conv 𝕜 μ) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [← norm_ofConv, ofConv_mul, ← norm_ofConv f, L1.norm_eq_integral_norm (ofConv f),
    ← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_smul])

theorem vadd_mul (c : G) (f g : L1Conv 𝕜 μ) :
    DomAddAct.mk c +ᵥ (f * g) = (DomAddAct.mk c +ᵥ f) * g := by
  let L : Lp 𝕜 1 μ →ₗᵢ[𝕜] Lp 𝕜 1 μ :=
    Lp.compMeasurePreservingₗᵢ 𝕜 (c + ·) (measurePreserving_add_left μ c)
  ext1
  calc ofConv (DomAddAct.mk c +ᵥ (f * g))
    _ = ∫ y, DomAddAct.mk c +ᵥ f y • (DomAddAct.mk (-y) +ᵥ ofConv g) ∂μ :=
      (L.integral_comp_comm _).symm
    _ = ∫ y, f y • (DomAddAct.mk (-y + c) +ᵥ ofConv g) ∂μ := by
      simp only [L1.translate_smul, vadd_vadd, ← DomAddAct.mk_add]
    _ = ∫ y, f (c + y) • (DomAddAct.mk (-(c + y) + c) +ᵥ ofConv g) ∂μ :=
      (integral_add_left_eq_self (fun y ↦ f y • (DomAddAct.mk (-y + c) +ᵥ ofConv g)) c).symm
    _ = ofConv ((DomAddAct.mk c +ᵥ f) * g) := by
      refine integral_congr_ae ?_
      filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk c) (ofConv f)] with y hy
      rw [ofConv_vadd, hy]
      simp

protected theorem zero_mul (f : L1Conv 𝕜 μ) : 0 * f = 0 := by
  ext1
  rw [ofConv_mul, ofConv_zero]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [Lp.coeFn_zero 𝕜 1 μ] with y hy
  rw [hy, Pi.zero_apply, zero_smul]

protected theorem mul_zero (f : L1Conv 𝕜 μ) : f * 0 = 0 := by
  ext1
  simp [ofConv_mul]

protected theorem smul_mul (c : 𝕜) (f g : L1Conv 𝕜 μ) : (c • f) * g = c • (f * g) := by
  ext1
  rw [ofConv_smul, ofConv_mul, ofConv_mul, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (ofConv f)] with y hy
  rw [ofConv_smul, hy, Pi.smul_apply, smul_assoc]

protected theorem mul_smul (c : 𝕜) (f g : L1Conv 𝕜 μ) : f * (c • g) = c • (f * g) := by
  ext1
  simp only [ofConv_smul, ofConv_mul, L1.translate_smul, smul_comm _ c, integral_smul]

variable [LocallyCompactSpace G] [μ.Regular]

protected theorem mul_add (f g h : L1Conv 𝕜 μ) : f * (g + h) = f * g + f * h := by
  ext1
  simp only [ofConv_add, ofConv_mul, DomAddAct.vadd_Lp_add, smul_add]
  exact integral_add (L1.integrable_smul_translate _ _) (L1.integrable_smul_translate _ _)

protected theorem add_mul (f g h : L1Conv 𝕜 μ) : (f + g) * h = f * h + g * h := by
  ext1
  rw [ofConv_add, ofConv_mul, ofConv_mul, ofConv_mul,
    ← integral_add (L1.integrable_smul_translate _ _) (L1.integrable_smul_translate _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (ofConv f) (ofConv g)] with y hy
  rw [ofConv_add, hy, Pi.add_apply, add_smul]

protected theorem mul_assoc (f g h : L1Conv 𝕜 μ) : f * g * h = f * (g * h) := by
  -- `· * h` is continuous linear, so it commutes with the integral.
  let R : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ := LinearMap.mkContinuous
    { toFun k := ofConv (toConv k * h)
      map_add' k k' := by simp [L1Conv.add_mul]
      map_smul' c k := by simp [L1Conv.smul_mul] } ‖h‖
    fun k ↦ (L1Conv.norm_mul_le (toConv k) h).trans_eq (mul_comm _ _)
  ext1
  calc ofConv (f * g * h)
    _ = ∫ y, ofConv (toConv (f y • (DomAddAct.mk (-y) +ᵥ ofConv g)) * h) ∂μ :=
      (R.integral_comp_comm (L1.integrable_smul_translate _ _)).symm
    _ = ofConv (f * (g * h)) := by
      simp only [toConv_smul, L1Conv.smul_mul, ofConv_smul, toConv_vadd, toConv_ofConv,
        ← vadd_mul, ofConv_vadd]
      rfl

noncomputable instance instNonUnitalNormedRing : NonUnitalNormedRing (L1Conv 𝕜 μ) where
  __ := (inferInstance : NormedAddCommGroup (L1Conv 𝕜 μ))
  left_distrib := L1Conv.mul_add
  right_distrib := L1Conv.add_mul
  zero_mul := L1Conv.zero_mul
  mul_zero := L1Conv.mul_zero
  mul_assoc := L1Conv.mul_assoc
  norm_mul_le := L1Conv.norm_mul_le

instance instIsScalarTower : IsScalarTower 𝕜 (L1Conv 𝕜 μ) (L1Conv 𝕜 μ) where
  smul_assoc := L1Conv.smul_mul

instance instSMulCommClass : SMulCommClass 𝕜 (L1Conv 𝕜 μ) (L1Conv 𝕜 μ) where
  smul_comm c f g := (L1Conv.mul_smul c f g).symm

end AddGroup

/-! ### The involution -/

section Star

variable [AddGroup G] [MeasurableNeg G] {μ : Measure G} [μ.IsNegInvariant]

/-- The involution `f ↦ (x ↦ conj (f (-x)))` of `L¹(G)`. -/
noncomputable instance : Star (L1Conv 𝕜 μ) where
  star f := toConv <|
    Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg μ) (star (ofConv f))

theorem ofConv_star (f : L1Conv 𝕜 μ) :
    ofConv (star f) =
      Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg μ) (star (ofConv f)) :=
  rfl

theorem coeFn_star (f : L1Conv 𝕜 μ) : (star f : L1Conv 𝕜 μ) =ᵐ[μ] fun x ↦ conj (f (-x)) :=
  (Lp.coeFn_compMeasurePreserving _ _).trans <| (Lp.coeFn_star (ofConv f)).comp_tendsto
    (Measure.measurePreserving_neg μ).quasiMeasurePreserving.tendsto_ae

noncomputable instance : InvolutiveStar (L1Conv 𝕜 μ) where
  star_involutive f := by
    refine L1Conv.ext (Lp.ext ?_)
    filter_upwards [coeFn_star (star f),
      (Measure.measurePreserving_neg μ).quasiMeasurePreserving.tendsto_ae.eventually
        (coeFn_star f)] with x h₁ h₂
    rw [h₁, h₂, neg_neg, RCLike.conj_conj]

noncomputable instance : StarAddMonoid (L1Conv 𝕜 μ) where
  star_add f g := by
    refine L1Conv.ext (Lp.ext ?_)
    filter_upwards [coeFn_star (f + g), coeFn_star f, coeFn_star g,
      Lp.coeFn_add (ofConv (star f)) (ofConv (star g)),
      (Measure.measurePreserving_neg μ).quasiMeasurePreserving.tendsto_ae.eventually
        (Lp.coeFn_add (ofConv f) (ofConv g))] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁]
    simp only [ofConv_add]
    rw [h₄, h₅, Pi.add_apply, Pi.add_apply, h₂, h₃, map_add]

instance : StarModule 𝕜 (L1Conv 𝕜 μ) where
  star_smul c f := by
    refine L1Conv.ext (Lp.ext ?_)
    filter_upwards [coeFn_star (c • f), coeFn_star f, Lp.coeFn_smul (star c) (ofConv (star f)),
      (Measure.measurePreserving_neg μ).quasiMeasurePreserving.tendsto_ae.eventually
        (Lp.coeFn_smul c (ofConv f))] with x h₁ h₂ h₃ h₄
    rw [h₁]
    simp only [ofConv_smul]
    rw [h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂, smul_eq_mul, smul_eq_mul, map_mul]
    rfl

instance : NormedStarGroup (L1Conv 𝕜 μ) where
  norm_star_le f := by
    rw [← norm_ofConv, ofConv_star, Lp.norm_compMeasurePreserving, ← norm_ofConv f, Lp.norm_def,
      Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star _), eLpNorm_star]

end Star

section AddCommGroup

variable [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

/-- On continuous functions with compact support, the product is `MeasureTheory.convolution`. -/
theorem coeFn_mul_of_hasCompactSupport {f g : G → 𝕜} (hf : Continuous f)
    (hf' : HasCompactSupport f) (hg : Continuous g) (hg' : HasCompactSupport g) :
    (toConv ((hf.integrable_of_hasCompactSupport hf').toL1 f) *
      toConv ((hg.integrable_of_hasCompactSupport hg').toL1 g) :
    L1Conv 𝕜 μ) =ᵐ[μ] f ⋆[.mul 𝕜 𝕜, μ] g := by
  set F : Lp 𝕜 1 μ := (hf.integrable_of_hasCompactSupport hf').toL1 f
  set K : Lp 𝕜 1 μ := (hg.integrable_of_hasCompactSupport hg').toL1 g
  have hF : F =ᵐ[μ] f := Integrable.coeFn_toL1 _
  have hK : K =ᵐ[μ] g := Integrable.coeFn_toL1 _
  let k (x y : G) : 𝕜 := f y * g (x - y)
  have hk : Continuous (Function.uncurry k) := by fun_prop
  have hk' : HasCompactSupport (Function.uncurry k) := by
    refine .intro ((hg'.isCompact.add hf'.isCompact).prod hf'.isCompact) fun p hp ↦ ?_
    by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    exact hp ⟨⟨_, subset_tsupport _ h2, _, subset_tsupport _ h1, sub_add_cancel _ _⟩,
      subset_tsupport _ h1⟩
  have hfg : Integrable (f ⋆[.mul 𝕜 𝕜, μ] g) μ := by
    refine (hg'.continuous_convolution_right _ hf.locallyIntegrable
      hg).integrable_of_hasCompactSupport (.intro (hg'.isCompact.add hf'.isCompact) fun x hx ↦ ?_)
    by_contra h
    exact hx (Set.add_subset_add (subset_tsupport g) (subset_tsupport f)
      (support_convolution_subset_swap _ h))
  -- Compare the integrals over sets of finite measure, using Fubini for `k`.
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _) hfg
    fun s hs hμs ↦ ?_
  have : Fact (μ s < ∞) := ⟨hμs⟩
  let T : Lp 𝕜 1 μ →L[𝕜] 𝕜 := (L1.integralCLM' 𝕜).comp (LpToLpRestrictCLM G 𝕜 𝕜 μ 1 s)
  have hT (h : Lp 𝕜 1 μ) : T h = ∫ x in s, h x ∂μ := by
    rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq', L1.integral_eq_integral,
      integral_congr_ae (LpToLpRestrictCLM_coeFn 𝕜 s h)]
  calc ∫ x in s, (toConv F * toConv K : L1Conv 𝕜 μ) x ∂μ
    _ = ∫ y, T (F y • (DomAddAct.mk (-y) +ᵥ K)) ∂μ := by
      rw [← hT, ofConv_mul, T.integral_comp_comm (L1.integrable_smul_translate F K)]
    _ = ∫ y, ∫ x in s, k x y ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hF] with y hy
      rw [map_smul, hT, smul_eq_mul, hy, ← integral_const_mul]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-y)) K,
        (measurePreserving_add_left μ (-y)).quasiMeasurePreserving.tendsto_ae.eventually hK]
        with x hx hx'
      rw [hx, Equiv.symm_apply_apply, vadd_eq_add, hx', neg_add_eq_sub]
    _ = ∫ x in s, ∫ y, k x y ∂μ ∂μ := (integral_integral_swap_of_hasCompactSupport hk hk').symm

omit [μ.Regular] in
/-- If `G` is second countable, the product is `MeasureTheory.convolution` almost everywhere. -/
theorem coeFn_mul [SecondCountableTopology G] (f g : L1Conv 𝕜 μ) :
    (f * g : L1Conv 𝕜 μ) =ᵐ[μ] f ⋆[.mul 𝕜 𝕜, μ] g := by
  have hf := L1.integrable_coeFn (ofConv f)
  have hg := L1.integrable_coeFn (ofConv g)
  let k (x y : G) : 𝕜 := f y * g (x - y)
  -- Compare the integrals over sets of finite measure, using Fubini for `k`.
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _)
    (hf.integrable_convolution _ hg) fun s hs hμs ↦ ?_
  have hk : Integrable (Function.uncurry k) ((μ.restrict s).prod μ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hf.convolution_integrand (.mul 𝕜 𝕜) hg).restrict
  have : Fact (μ s < ∞) := ⟨hμs⟩
  let T : Lp 𝕜 1 μ →L[𝕜] 𝕜 := (L1.integralCLM' 𝕜).comp (LpToLpRestrictCLM G 𝕜 𝕜 μ 1 s)
  have hT (h : Lp 𝕜 1 μ) : T h = ∫ x in s, h x ∂μ := by
    rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq', L1.integral_eq_integral,
      integral_congr_ae (LpToLpRestrictCLM_coeFn 𝕜 s h)]
  calc ∫ x in s, (f * g : L1Conv 𝕜 μ) x ∂μ
    _ = ∫ y, T (f y • (DomAddAct.mk (-y) +ᵥ ofConv g)) ∂μ := by
      rw [← hT, ofConv_mul, T.integral_comp_comm (L1.integrable_smul_translate _ _)]
    _ = ∫ y, ∫ x in s, k x y ∂μ ∂μ := by
      congr 1 with y
      rw [map_smul, hT, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-y)) (ofConv g)] with x hx
      rw [hx, Equiv.symm_apply_apply, vadd_eq_add, neg_add_eq_sub]
    _ = ∫ x in s, ∫ y, k x y ∂μ ∂μ := (integral_integral_swap hk).symm

protected theorem mul_comm (f g : L1Conv 𝕜 μ) : f * g = g * f := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  -- By density, we may assume that `f` and `g` are continuous with compact support.
  refine (Lp.dense_hasCompactSupport_continuous ENNReal.one_ne_top).denseRange_subtypeVal
    |>.induction_on₂ (p := fun f g ↦ toConv f * toConv g = toConv g * toConv f)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_ f g
  rintro ⟨f, φ, hf, hφ', hφ⟩ ⟨g, ψ, hg, hψ', hψ⟩
  obtain rfl : f = (hφ.integrable_of_hasCompactSupport hφ').toL1 φ :=
    Lp.ext (hf.trans (Integrable.coeFn_toL1 _).symm)
  obtain rfl : g = (hψ.integrable_of_hasCompactSupport hψ').toL1 ψ :=
    Lp.ext (hg.trans (Integrable.coeFn_toL1 _).symm)
  refine L1Conv.ext (Lp.ext ((coeFn_mul_of_hasCompactSupport hφ hφ' hψ hψ').trans ?_))
  rw [← convolution_flip, ContinuousLinearMap.flip_mul]
  exact (coeFn_mul_of_hasCompactSupport hψ hψ' hφ hφ').symm

noncomputable instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing (L1Conv 𝕜 μ) where
  __ := (inferInstance : NonUnitalNormedRing (L1Conv 𝕜 μ))
  mul_comm := L1Conv.mul_comm

omit [LocallyCompactSpace G] [μ.Regular] in
theorem star_vadd [μ.IsNegInvariant] (c : G) (f : L1Conv 𝕜 μ) :
    star (DomAddAct.mk c +ᵥ f) = DomAddAct.mk (-c) +ᵥ star f := by
  refine L1Conv.ext (Lp.ext ?_)
  filter_upwards [coeFn_star (DomAddAct.mk c +ᵥ f),
    (Measure.measurePreserving_neg μ).quasiMeasurePreserving.tendsto_ae.eventually
      (DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk c) (ofConv f)),
    DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-c)) (ofConv (star f)),
    (measurePreserving_add_left μ (-c)).quasiMeasurePreserving.tendsto_ae.eventually
      (coeFn_star f)] with x h₁ h₂ h₃ h₄
  simp only [Equiv.symm_apply_apply, vadd_eq_add] at h₂ h₃
  rw [h₁]
  simp only [ofConv_vadd]
  rw [h₂, h₃, h₄, neg_add_rev, neg_neg, add_comm]

protected theorem star_mul (f g : L1Conv 𝕜 μ) : star (f * g) = star g * star f := by
  -- `star` is continuous and conjugate-linear, so it commutes with the integral.
  let S : Lp 𝕜 1 μ →SL[starRingEnd 𝕜] Lp 𝕜 1 μ := LinearMap.mkContinuous
    { toFun k := ofConv (star (toConv k))
      map_add' k k' := by simp
      map_smul' c k := by simp } 1
    fun k ↦ by simp
  rw [L1Conv.mul_comm (star g)]
  ext1
  calc ofConv (star (f * g))
    _ = S (∫ y, f y • (DomAddAct.mk (-y) +ᵥ ofConv g) ∂μ) := rfl
    _ = ∫ y, S (f y • (DomAddAct.mk (-y) +ᵥ ofConv g)) ∂μ :=
      (S.integral_comp_commSL RCLike.conj_smul (L1.integrable_smul_translate _ _)).symm
    _ = ∫ y, conj (f y) • (DomAddAct.mk y +ᵥ ofConv (star g)) ∂μ := by
      simp [S, star_vadd, -DomAddAct.mk_neg]
    _ = ∫ y, conj (f (-y)) • (DomAddAct.mk (-y) +ᵥ ofConv (star g)) ∂μ :=
      (integral_neg_eq_self (fun y ↦ conj (f y) • (DomAddAct.mk y +ᵥ ofConv (star g))) μ).symm
    _ = ofConv (star f * star g) := by
      rw [ofConv_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_star f] with y hy
      rw [hy]

/-- If `G` is commutative, `L¹(G)` is a `⋆`-ring under the involution
`f ↦ (x ↦ conj (f (-x)))`. -/
noncomputable instance instStarRing : StarRing (L1Conv 𝕜 μ) where
  __ := (inferInstance : StarAddMonoid (L1Conv 𝕜 μ))
  star_mul := L1Conv.star_mul

end AddCommGroup

end L1Conv

end MeasureTheory
