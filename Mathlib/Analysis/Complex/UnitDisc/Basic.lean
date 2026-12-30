/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Group.NatPowAssoc
public import Mathlib.Algebra.Group.PNatPowAssoc
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Poincaré disc

In this file we define `Complex.UnitDisc` to be the unit disc in the complex plane. We also
introduce some basic operations on this disc.
-/

@[expose] public section

open Set Function Metric Filter
open scoped ComplexConjugate Topology

noncomputable section

namespace Complex

/-- The complex unit disc, denoted as `𝔻` within the Complex namespace -/
def UnitDisc : Type :=
  Subsemigroup.unitBall ℂ deriving TopologicalSpace

/-- The complex closed unit disc, denoted as `𝕔𝔻` within the Complex namespace -/
def UnitClosedDisc : Type :=
  Submonoid.unitClosedBall ℂ deriving TopologicalSpace

@[inherit_doc] scoped[Complex.UnitDisc] notation "𝔻" => Complex.UnitDisc
@[inherit_doc] scoped[Complex.UnitDisc] notation "𝕔𝔻" => Complex.UnitClosedDisc

open scoped UnitDisc

namespace UnitDisc

/-- Coercion to `ℂ`. -/
@[coe] protected def coe : 𝔻 → ℂ := Subtype.val

instance instCommSemigroup : CommSemigroup UnitDisc := inferInstanceAs <| CommSemigroup (ball _ _)

instance instSemigroupWithZero : SemigroupWithZero UnitDisc :=
  inferInstanceAs <| SemigroupWithZero (ball _ _)

instance instIsCancelMulZero : IsCancelMulZero UnitDisc :=
  inferInstanceAs <| IsCancelMulZero (ball _ _)

instance instHasDistribNeg : HasDistribNeg UnitDisc :=
  inferInstanceAs <| HasDistribNeg (ball _ _)

instance instCoe : Coe UnitDisc ℂ := ⟨UnitDisc.coe⟩

@[ext]
theorem coe_injective : Injective ((↑) : 𝔻 → ℂ) :=
  Subtype.coe_injective

@[simp, norm_cast]
theorem coe_inj {z w : 𝔻} : (z : ℂ) = w ↔ z = w := Subtype.val_inj

@[fun_prop]
theorem isEmbedding_coe : Topology.IsEmbedding ((↑) : 𝔻 → ℂ) := .subtypeVal

@[fun_prop]
theorem isOpenEmbedding_coe : Topology.IsOpenEmbedding ((↑) : 𝔻 → ℂ) :=
  isOpen_ball.isOpenEmbedding_subtypeVal

@[simp]
theorem range_coe : range ((↑) : 𝔻 → ℂ) = ball 0 1 := Subtype.range_coe

@[fun_prop]
theorem continuous_coe : Continuous ((↑) : 𝔻 → ℂ) := isEmbedding_coe.continuous

theorem norm_lt_one (z : 𝔻) : ‖(z : ℂ)‖ < 1 :=
  mem_ball_zero_iff.1 z.property

theorem norm_ne_one (z : 𝔻) : ‖(z : ℂ)‖ ≠ 1 :=
  z.norm_lt_one.ne

theorem sq_norm_lt_one (z : 𝔻) : ‖(z : ℂ)‖ ^ 2 < 1 := by
  rw [sq_lt_one_iff_abs_lt_one, abs_norm]
  exact z.norm_lt_one

theorem normSq_lt_one (z : 𝔻) : normSq z < 1 := by
  rw [← Complex.norm_mul_self_eq_normSq, ← sq]
  exact z.sq_norm_lt_one

theorem coe_ne_one (z : 𝔻) : (z : ℂ) ≠ 1 :=
  ne_of_apply_ne (‖·‖) <| by simp [z.norm_ne_one]

theorem coe_ne_neg_one (z : 𝔻) : (z : ℂ) ≠ -1 :=
  ne_of_apply_ne (‖·‖) <| by simpa [norm_neg] using z.norm_ne_one

theorem one_add_coe_ne_zero (z : 𝔻) : (1 + z : ℂ) ≠ 0 :=
  mt neg_eq_iff_add_eq_zero.2 z.coe_ne_neg_one.symm

@[simp, norm_cast]
theorem coe_mul (z w : 𝔻) : ↑(z * w) = (z * w : ℂ) :=
  rfl

@[simp, norm_cast]
theorem coe_neg (z : 𝔻) : ↑(-z) = (-z : ℂ) := rfl

/-- A constructor that assumes `‖z‖ < 1` instead of `dist z 0 < 1` and returns an element
of `𝔻` instead of `↥Metric.ball (0 : ℂ) 1`. -/
def mk (z : ℂ) (hz : ‖z‖ < 1) : 𝔻 :=
  ⟨z, mem_ball_zero_iff.2 hz⟩

instance : CanLift ℂ 𝔻 (↑) (‖·‖ < 1) where
  prf z hz := ⟨mk z hz, rfl⟩

/-- A cases eliminator that makes `cases z` use `UnitDisc.mk` instead of `Subtype.mk`. -/
@[elab_as_elim, cases_eliminator]
protected def casesOn {motive : 𝔻 → Sort*} (mk : ∀ z hz, motive (.mk z hz)) (z : 𝔻) :
    motive z :=
  mk z z.norm_lt_one

@[simp]
theorem casesOn_mk {motive : 𝔻 → Sort*} (mk' : ∀ z hz, motive (.mk z hz)) {z : ℂ} (hz : ‖z‖ < 1) :
    (mk z hz).casesOn mk' = mk' z hz :=
  rfl

@[simp]
theorem coe_mk (z : ℂ) (hz : ‖z‖ < 1) : (mk z hz : ℂ) = z :=
  rfl

@[simp]
theorem mk_coe (z : 𝔻) (hz : ‖(z : ℂ)‖ < 1 := z.norm_lt_one) : mk z hz = z :=
  Subtype.eta _ _

@[simp]
theorem mk_inj {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : mk z hz = mk w hw ↔ z = w :=
  Subtype.mk_eq_mk

protected theorem «forall» {p : 𝔻 → Prop} : (∀ z, p z) ↔ ∀ z hz, p (mk z hz) :=
  ⟨fun h z hz ↦ h (mk z hz), fun h z ↦ h z z.norm_lt_one⟩

protected theorem «exists» {p : 𝔻 → Prop} : (∃ z, p z) ↔ ∃ z hz, p (mk z hz) :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, z.norm_lt_one, hz⟩, fun ⟨z, hz, h⟩ ↦ ⟨mk z hz, h⟩⟩

@[simp]
theorem mk_neg (z : ℂ) (hz : ‖-z‖ < 1) : mk (-z) hz = -mk z (norm_neg z ▸ hz) :=
  rfl

@[simp]
theorem coe_zero : ((0 : 𝔻) : ℂ) = 0 :=
  rfl

@[simp]
theorem coe_eq_zero {z : 𝔻} : (z : ℂ) = 0 ↔ z = 0 :=
  coe_injective.eq_iff' coe_zero

@[simp] theorem mk_zero : mk 0 (by simp) = 0 := rfl

@[simp] theorem mk_eq_zero {z : ℂ} (hz : ‖z‖ < 1) : mk z hz = 0 ↔ z = 0 := by simp [← coe_inj]

instance : Inhabited 𝔻 :=
  ⟨0⟩

instance instMulActionCircle : MulAction Circle 𝔻 :=
  inferInstanceAs <| MulAction (sphere _ _) (ball _ _)

instance instIsScalarTower_circle_circle : IsScalarTower Circle Circle 𝔻 :=
  inferInstanceAs <| IsScalarTower (sphere _ _) (sphere _ _) (ball _ _)

instance instIsScalarTower_circle : IsScalarTower Circle 𝔻 𝔻 :=
  inferInstanceAs <| IsScalarTower (sphere _ _) (ball _ _) (ball _ _)

instance instSMulCommClass_circle_left : SMulCommClass Circle 𝔻 𝔻 :=
  inferInstanceAs <| SMulCommClass (sphere _ _) (ball _ _) (ball _ _)

instance instSMulCommClass_circle_right : SMulCommClass 𝔻 Circle 𝔻 :=
  SMulCommClass.symm _ _ _

@[simp, norm_cast]
theorem coe_circle_smul (z : Circle) (w : 𝔻) : ↑(z • w) = (z * w : ℂ) :=
  rfl

instance : Pow UnitDisc ℕ+ where
  pow z n := ⟨(z : ℂ) ^ n, by simp [← npow_val_eq_ppow, pow_lt_one_iff_of_nonneg, z.norm_lt_one]⟩

@[simp, norm_cast]
theorem coe_ppow (z : 𝔻) (n : ℕ+) : ((z ^ n : 𝔻) : ℂ) = z ^ (n : ℕ) := by
  induction n using Semigroup.ppow_induction z with
  | h1 => simp
  | hsucc n IH => simp [pow_succ, IH]

@[fun_prop]
theorem continuous_ppow (n : ℕ+) : Continuous (· ^ n : 𝔻 → 𝔻) := by
  simp only [isEmbedding_coe.continuous_iff, Function.comp_def, coe_ppow]
  fun_prop

@[simp]
theorem ppow_eq_zero {z : 𝔻} {n : ℕ+} : z ^ n = 0 ↔ z = 0 := by
  rw [← coe_inj, coe_ppow]
  simp

instance : PNatPowAssoc 𝔻 where
  ppow_add' m n z := by simpa [← coe_inj] using mod_cast pow_add (z : ℂ) m n
  ppow_one' z := by simp [← coe_inj]

theorem tendsto_ppow_atTop_nhds_zero (z : 𝔻) :
    Tendsto (fun n : ℕ+ ↦ z ^ n) atTop (𝓝 0) := by
  simp only [isEmbedding_coe.tendsto_nhds_iff, comp_def, coe_ppow]
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr z.norm_lt_one
    |>.comp Pos.tendsto_val_atTop_atTop

/-- Real part of a point of the unit disc. -/
def re (z : 𝔻) : ℝ :=
  Complex.re z

/-- Imaginary part of a point of the unit disc. -/
def im (z : 𝔻) : ℝ :=
  Complex.im z

@[simp, norm_cast]
theorem re_coe (z : 𝔻) : (z : ℂ).re = z.re :=
  rfl

@[simp, norm_cast]
theorem im_coe (z : 𝔻) : (z : ℂ).im = z.im :=
  rfl

@[simp]
theorem re_neg (z : 𝔻) : (-z).re = -z.re :=
  rfl

@[simp]
theorem im_neg (z : 𝔻) : (-z).im = -z.im :=
  rfl

@[simp] theorem re_zero : re 0 = 0 := rfl
@[simp] theorem im_zero : im 0 = 0 := rfl

/-- Conjugate point of the unit disc. -/
instance : Star 𝔻 where
  star z := mk (conj z) <| (norm_conj z).symm ▸ z.norm_lt_one

@[simp] theorem coe_star (z : 𝔻) : (↑(star z) : ℂ) = conj ↑z := rfl

@[simp]
protected theorem star_eq_zero {z : 𝔻} : star z = 0 ↔ z = 0 := by
  simp [← coe_eq_zero]

@[simp]
protected theorem star_zero : star (0 : 𝔻) = 0 := by simp

instance : InvolutiveStar 𝔻 where
  star_involutive z := by ext; simp

@[simp] protected theorem star_neg (z : 𝔻) : star (-z) = -(star z) := rfl

@[simp] protected theorem re_star (z : 𝔻) : (star z).re = z.re := rfl

@[simp] protected theorem im_star (z : 𝔻) : (star z).im = -z.im := rfl

instance : StarMul 𝔻 where
  star_mul z w := coe_injective <| by simp [mul_comm]

section ofComplex

/-- A section `ℂ → 𝔻` of the natural inclusion map, bundled as an `OpenPartialHomeomorph`. -/
def ofComplex : OpenPartialHomeomorph ℂ 𝔻 := (isOpenEmbedding_coe.toOpenPartialHomeomorph _).symm

@[simp]
theorem ofComplex_coe (z : 𝔻) : ofComplex (z : ℂ) = z :=
  isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv ..

@[simp] lemma coe_symm_ofComplex : ⇑ofComplex.symm = UnitDisc.coe := rfl

theorem ofComplex_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : ofComplex z = mk z hz :=
  ofComplex_coe (mk z hz)

theorem coe_ofComplex {z : ℂ} (hz : ‖z‖ < 1) : (ofComplex z : ℂ) = z := by
  rw [ofComplex_of_norm_lt_one hz, coe_mk]

theorem coe_comp_ofComplex_eventuallyEq_id {z : ℂ} (hz : ‖z‖ < 1) :
    UnitDisc.coe ∘ ofComplex =ᶠ[𝓝 z] id := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  exact coe_ofComplex (mem_ball_zero_iff.mp hw)

end ofComplex

end UnitDisc

namespace UnitClosedDisc

/-- Coercion to `ℂ`. -/
@[coe] protected def coe : 𝕔𝔻 → ℂ := Subtype.val

instance : Coe 𝕔𝔻 ℂ := ⟨UnitClosedDisc.coe⟩

@[ext]
theorem coe_injective : Injective ((↑) : 𝕔𝔻 → ℂ) :=
  Subtype.coe_injective

@[simp, norm_cast]
theorem coe_inj {z w : 𝕔𝔻} : (z : ℂ) = w ↔ z = w := Subtype.val_inj

@[fun_prop]
theorem isEmbedding_coe : Topology.IsEmbedding ((↑) : 𝕔𝔻 → ℂ) := .subtypeVal

@[fun_prop]
theorem continuous_coe : Continuous ((↑) : 𝕔𝔻 → ℂ) := isEmbedding_coe.continuous

theorem norm_le_one (z : 𝕔𝔻) : ‖(z : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 z.property

theorem sq_norm_lt_one (z : 𝕔𝔻) : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one, abs_norm]
  exact z.norm_le_one

theorem normSq_lt_one (z : 𝕔𝔻) : normSq z ≤ 1 := by
  rw [← Complex.norm_mul_self_eq_normSq, ← sq]
  exact z.sq_norm_lt_one

instance : Pow 𝕔𝔻 ℕ where
  pow z n := ⟨z ^ n, by simp [pow_le_one₀ (norm_nonneg _) z.norm_le_one]⟩

instance : MonoidWithZero 𝕔𝔻 := inferInstanceAs <| MonoidWithZero (closedBall _ _)

instance : IsCancelMulZero 𝕔𝔻 :=
  inferInstanceAs <| IsCancelMulZero (closedBall _ _)

instance : HasDistribNeg 𝕔𝔻 :=
  inferInstanceAs <| HasDistribNeg (closedBall _ _)

@[simp, norm_cast]
theorem coe_mul (z w : 𝕔𝔻) : ↑(z * w) = (z * w : ℂ) :=
  rfl

@[simp, norm_cast]
theorem coe_neg (z : 𝕔𝔻) : ↑(-z) = (-z : ℂ) := rfl

/-- A constructor that assumes `‖z‖ < 1` instead of `dist z 0 < 1` and returns an element
of `𝕔𝔻` instead of `↥Metric.ball (0 : ℂ) 1`. -/
def mk (z : ℂ) (hz : ‖z‖ ≤ 1) : 𝕔𝔻 :=
  ⟨z, mem_closedBall_zero_iff.2 hz⟩

instance : CanLift ℂ 𝕔𝔻 (↑) (‖·‖ ≤ 1) where
  prf z hz := ⟨mk z hz, rfl⟩

/-- A cases eliminator that makes `cases z` use `UnitClosedDisc.mk` instead of `Subtype.mk`. -/
@[elab_as_elim, cases_eliminator]
protected def casesOn {motive : 𝕔𝔻 → Sort*} (mk : ∀ z hz, motive (.mk z hz)) (z : 𝕔𝔻) :
    motive z :=
  mk z z.norm_le_one

@[simp]
theorem casesOn_mk {motive : 𝕔𝔻 → Sort*} (mk' : ∀ z hz, motive (.mk z hz)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (mk z hz).casesOn mk' = mk' z hz :=
  rfl

@[simp]
theorem coe_mk (z : ℂ) (hz : ‖z‖ ≤ 1) : (mk z hz : ℂ) = z :=
  rfl

@[simp]
theorem mk_coe (z : 𝕔𝔻) (hz : ‖(z : ℂ)‖ ≤ 1 := z.norm_le_one) : mk z hz = z :=
  Subtype.eta _ _

@[simp]
theorem mk_inj {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) : mk z hz = mk w hw ↔ z = w :=
  Subtype.mk_eq_mk

protected theorem «forall» {p : 𝕔𝔻 → Prop} : (∀ z, p z) ↔ ∀ z hz, p (mk z hz) :=
  ⟨fun h z hz ↦ h (mk z hz), fun h z ↦ h z z.norm_le_one⟩

protected theorem «exists» {p : 𝕔𝔻 → Prop} : (∃ z, p z) ↔ ∃ z hz, p (mk z hz) :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, z.norm_le_one, hz⟩, fun ⟨z, hz, h⟩ ↦ ⟨mk z hz, h⟩⟩

@[simp]
theorem mk_neg (z : ℂ) (hz : ‖-z‖ ≤ 1) : mk (-z) hz = -mk z (norm_neg z ▸ hz) :=
  rfl

@[simp]
theorem coe_zero : ((0 : 𝕔𝔻) : ℂ) = 0 :=
  rfl

@[simp]
theorem coe_eq_zero {z : 𝕔𝔻} : (z : ℂ) = 0 ↔ z = 0 :=
  coe_injective.eq_iff' coe_zero

@[simp] theorem mk_zero : mk 0 (by simp) = 0 := rfl

@[simp] theorem mk_eq_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : mk z hz = 0 ↔ z = 0 := by simp [← coe_inj]

@[simp]
theorem coe_one : ((1 : 𝕔𝔻) : ℂ) = 1 :=
  rfl

@[simp]
theorem coe_eq_one {z : 𝕔𝔻} : (z : ℂ) = 1 ↔ z = 1 :=
  coe_injective.eq_iff' coe_one

@[simp] theorem mk_one : mk 1 (by simp) = 1 := rfl

@[simp] theorem mk_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) : mk z hz = 1 ↔ z = 1 := by simp [← coe_inj]

instance : Inhabited 𝕔𝔻 :=
  ⟨0⟩

instance : MulAction Circle 𝕔𝔻 :=
  inferInstanceAs <| MulAction (sphere _ _) (closedBall _ _)

instance : IsScalarTower Circle Circle 𝕔𝔻 :=
  inferInstanceAs <| IsScalarTower (sphere _ _) (sphere _ _) (closedBall _ _)

instance : IsScalarTower Circle 𝕔𝔻 𝕔𝔻 :=
  isScalarTower_sphere_closedBall_closedBall

instance : SMulCommClass Circle 𝕔𝔻 𝕔𝔻 :=
  instSMulCommClass_sphere_closedBall_closedBall

instance : SMulCommClass 𝕔𝔻 Circle 𝕔𝔻 :=
  SMulCommClass.symm _ _ _

instance instMulActionClosedBall : MulAction 𝕔𝔻 𝔻 :=
  inferInstanceAs <| MulAction (closedBall _ _) (ball _ _)

instance instIsScalarTower_closedBall_closedBall :
    IsScalarTower 𝕔𝔻 𝕔𝔻 𝔻 :=
  inferInstanceAs <| IsScalarTower (closedBall _ _) (closedBall _ _) (ball _ _)

instance instIsScalarTower_closedBall : IsScalarTower 𝕔𝔻 𝔻 𝔻 :=
  inferInstanceAs <| IsScalarTower (closedBall _ _) (ball _ _) (ball _ _)

instance instSMulCommClass_closedBall_left : SMulCommClass 𝕔𝔻 𝔻 𝔻 :=
  ⟨fun _ _ _ => Subtype.ext <| mul_left_comm _ _ _⟩

instance instSMulCommClass_closedBall_right : SMulCommClass 𝔻 𝕔𝔻 𝔻 :=
  SMulCommClass.symm _ _ _

instance instSMulCommClass_circle_closedBall : SMulCommClass Circle 𝕔𝔻 𝔻 :=
  inferInstanceAs <| SMulCommClass (sphere _ _) (closedBall _ _) (ball _ _)

instance instSMulCommClass_closedBall_circle : SMulCommClass 𝕔𝔻 Circle 𝔻 :=
  SMulCommClass.symm _ _ _

@[simp, norm_cast]
theorem coe_closedBall_smul (z : 𝕔𝔻) (w : 𝔻) : ↑(z • w) = (z * w : ℂ) :=
  rfl

@[simp, norm_cast]
theorem coe_circle_smul (z : Circle) (w : 𝕔𝔻) : ↑(z • w) = (z * w : ℂ) :=
  rfl

@[simp, norm_cast]
theorem coe_pow (z : 𝕔𝔻) (n : ℕ) : ((z ^ n : 𝕔𝔻) : ℂ) = z ^ (n : ℕ) := rfl

@[fun_prop]
theorem continuous_pow (n : ℕ) : Continuous (· ^ n : 𝕔𝔻 → 𝕔𝔻) := by
  simp only [isEmbedding_coe.continuous_iff, Function.comp_def, coe_pow]
  fun_prop

/-- Real part of a point of the unit disc. -/
def re (z : 𝕔𝔻) : ℝ :=
  Complex.re z

/-- Imaginary part of a point of the unit disc. -/
def im (z : 𝕔𝔻) : ℝ :=
  Complex.im z

@[simp, norm_cast]
theorem re_coe (z : 𝕔𝔻) : (z : ℂ).re = z.re :=
  rfl

@[simp, norm_cast]
theorem im_coe (z : 𝕔𝔻) : (z : ℂ).im = z.im :=
  rfl

@[simp]
theorem re_neg (z : 𝕔𝔻) : (-z).re = -z.re :=
  rfl

@[simp]
theorem im_neg (z : 𝕔𝔻) : (-z).im = -z.im :=
  rfl

@[simp] theorem re_zero : re 0 = 0 := rfl
@[simp] theorem im_zero : im 0 = 0 := rfl

/-- Conjugate point of the unit disc. -/
instance : Star 𝕔𝔻 where
  star z := mk (conj z) <| (norm_conj z).symm ▸ z.norm_le_one

@[simp] theorem coe_star (z : 𝕔𝔻) : (↑(star z) : ℂ) = conj ↑z := rfl

@[simp]
protected theorem star_eq_zero {z : 𝕔𝔻} : star z = 0 ↔ z = 0 := by
  simp [← coe_eq_zero]

@[simp]
protected theorem star_zero : star (0 : 𝕔𝔻) = 0 := by simp

instance : InvolutiveStar 𝕔𝔻 where
  star_involutive z := by ext; simp

@[simp] protected theorem star_neg (z : 𝕔𝔻) : star (-z) = -(star z) := rfl

@[simp] protected theorem re_star (z : 𝕔𝔻) : (star z).re = z.re := rfl

@[simp] protected theorem im_star (z : 𝕔𝔻) : (star z).im = -z.im := rfl

instance : StarMul 𝕔𝔻 where
  star_mul z w := coe_injective <| by simp [mul_comm]

end UnitClosedDisc

end Complex
