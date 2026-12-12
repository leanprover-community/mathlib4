/-
Copyright (c) 2023 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.ENNReal.Action
public import Mathlib.Topology.MetricSpace.Algebra

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Lemmas for `IsBoundedSMul` over normed additive groups

Lemmas which hold only in `NormedSpace α β` are provided in another file.

Notably we prove that `NonUnitalSeminormedRing`s have bounded actions by left- and right-
multiplication. This allows downstream files to write general results about `IsBoundedSMul`, and
then deduce `const_mul` and `mul_const` results as an immediate corollary.
-/

public section

open scoped NNReal ENNReal

variable {α β : Type*}

section SeminormedAddGroup

variable [SeminormedAddGroup α] [SeminormedAddGroup β] [SMulZeroClass α β]
variable [IsBoundedSMul α β] {r : α} {x : β}

@[bound]
theorem norm_smul_le (r : α) (x : β) : ‖r • x‖ ≤ ‖r‖ * ‖x‖ := by
  simpa [smul_zero] using dist_smul_pair r 0 x

@[bound]
theorem nnNorm_smul_le (r : α) (x : β) : ‖r • x‖₊ ≤ ‖r‖₊ * ‖x‖₊ :=
  norm_smul_le _ _

@[deprecated (since := "2026-10-31")] alias nnnorm_smul_le := nnNorm_smul_le

@[bound]
lemma eNorm_smul_le : ‖r • x‖ₑ ≤ ‖r‖ₑ * ‖x‖ₑ := by
  simpa [eNorm, ← ENNReal.coe_mul] using nnNorm_smul_le ..

@[deprecated (since := "2026-11-06")] alias enorm_smul_le := eNorm_smul_le

theorem dist_smul_le (s : α) (x y : β) : dist (s • x) (s • y) ≤ ‖s‖ * dist x y := by
  simpa only [dist_eq_norm_neg_add, add_zero, norm_neg] using dist_smul_pair s x y

theorem nnDist_smul_le (s : α) (x y : β) : nnDist (s • x) (s • y) ≤ ‖s‖₊ * nnDist x y :=
  dist_smul_le s x y

@[deprecated (since := "2026-11-07")] alias nndist_smul_le := nnDist_smul_le

theorem lipschitzWith_smul (s : α) : LipschitzWith ‖s‖₊ (s • · : β → β) :=
  lipschitzWith_iff_dist_le_mul.2 <| dist_smul_le _

theorem edist_smul_le (s : α) (x y : β) : edist (s • x) (s • y) ≤ ‖s‖₊ • edist x y :=
  lipschitzWith_smul s x y

end SeminormedAddGroup

/-- Left multiplication is bounded. -/
instance NonUnitalSeminormedRing.isBoundedSMul [NonUnitalSeminormedRing α] :
    IsBoundedSMul α α where
  dist_smul_pair' x y₁ y₂ := by simpa [mul_sub, dist_eq_norm] using norm_mul_le x (y₁ - y₂)
  dist_pair_smul' x₁ x₂ y := by simpa [sub_mul, dist_eq_norm] using norm_mul_le (x₁ - x₂) y

/-- Right multiplication is bounded. -/
instance NonUnitalSeminormedRing.isBoundedSMulOpposite [NonUnitalSeminormedRing α] :
    IsBoundedSMul αᵐᵒᵖ α where
  dist_smul_pair' x y₁ y₂ := by
    simpa [sub_mul, dist_eq_norm, mul_comm] using! norm_mul_le (y₁ - y₂) x.unop
  dist_pair_smul' x₁ x₂ y := by
    simpa [mul_sub, dist_eq_norm, mul_comm] using! norm_mul_le y (x₁ - x₂).unop

section SeminormedRing

variable [SeminormedRing α] [SeminormedAddCommGroup β] [Module α β]

theorem IsBoundedSMul.of_norm_smul_le (h : ∀ (r : α) (x : β), ‖r • x‖ ≤ ‖r‖ * ‖x‖) :
    IsBoundedSMul α β :=
  { dist_smul_pair' := fun a b₁ b₂ => by simpa [smul_sub, dist_eq_norm] using h a (b₁ - b₂)
    dist_pair_smul' := fun a₁ a₂ b => by simpa [sub_smul, dist_eq_norm] using h (a₁ - a₂) b }

theorem IsBoundedSMul.of_eNorm_smul_le (h : ∀ (r : α) (x : β), ‖r • x‖ₑ ≤ ‖r‖ₑ * ‖x‖ₑ) :
    IsBoundedSMul α β :=
  .of_norm_smul_le (by simpa [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using! h)

@[deprecated (since := "2026-11-06")]
alias IsBoundedSMul.of_enorm_smul_le := IsBoundedSMul.of_eNorm_smul_le

theorem IsBoundedSMul.of_nnNorm_smul_le (h : ∀ (r : α) (x : β), ‖r • x‖₊ ≤ ‖r‖₊ * ‖x‖₊) :
    IsBoundedSMul α β := .of_norm_smul_le h

@[deprecated (since := "2026-10-31")]
alias IsBoundedSMul.of_nnnorm_smul_le := IsBoundedSMul.of_nnNorm_smul_le

end SeminormedRing

section NormSMulClass

/-- Mixin class for scalar-multiplication actions with a strictly multiplicative norm, i.e.
`‖r • x‖ = ‖r‖ * ‖x‖`. -/
class NormSMulClass (α β : Type*) [Norm α] [Norm β] [SMul α β] : Prop where
  protected norm_smul (r : α) (x : β) : ‖r • x‖ = ‖r‖ * ‖x‖

lemma norm_smul [Norm α] [Norm β] [SMul α β] [NormSMulClass α β] (r : α) (x : β) :
    ‖r • x‖ = ‖r‖ * ‖x‖ :=
  NormSMulClass.norm_smul r x

instance (priority := 100) NormMulClass.toNormSMulClass [Norm α] [Mul α] [NormMulClass α] :
    NormSMulClass α α where
  norm_smul := norm_mul

instance (priority := 100) NormMulClass.toNormSMulClass_op [SeminormedRing α] [NormMulClass α] :
    NormSMulClass αᵐᵒᵖ α where
  norm_smul a b := mul_comm ‖b‖ ‖a‖ ▸ norm_mul b a.unop

/-- Mixin class for scalar-multiplication actions with a strictly multiplicative norm, i.e.
`‖r • x‖ₑ = ‖r‖ₑ * ‖x‖ₑ`. -/
class ENormSMulClass (α β : Type*) [ENorm α] [ENorm β] [SMul α β] : Prop where
  protected eNorm_smul (r : α) (x : β) : ‖r • x‖ₑ = ‖r‖ₑ * ‖x‖ₑ

@[deprecated (since := "2026-11-06")]
protected alias ENormSMulClass.enorm_smul := ENormSMulClass.eNorm_smul

lemma eNorm_smul [ENorm α] [ENorm β] [SMul α β] [ENormSMulClass α β] (r : α) (x : β) :
    ‖r • x‖ₑ = ‖r‖ₑ * ‖x‖ₑ :=
  ENormSMulClass.eNorm_smul r x

@[deprecated (since := "2026-11-06")] alias enorm_smul := eNorm_smul

variable [SeminormedRing α] [SeminormedAddGroup β] [SMul α β]

theorem NormSMulClass.of_nnNorm_smul (h : ∀ (r : α) (x : β), ‖r • x‖₊ = ‖r‖₊ * ‖x‖₊) :
    NormSMulClass α β where
  norm_smul r b := congr($(h r b).toReal)

@[deprecated (since := "2026-10-31")]
alias NormSMulClass.of_nnnorm_smul := NormSMulClass.of_nnNorm_smul

variable [NormSMulClass α β]

theorem nnNorm_smul (r : α) (x : β) : ‖r • x‖₊ = ‖r‖₊ * ‖x‖₊ :=
  NNReal.eq <| norm_smul r x

@[deprecated (since := "2026-10-31")] alias nnnorm_smul := nnNorm_smul

instance (priority := 100) : ENormSMulClass α β where
  eNorm_smul r x := by simp [eNorm, nnNorm_smul]

instance Pi.instNormSMulClass {ι : Type*} {β : ι → Type*} [Fintype ι]
    [∀ i, SeminormedAddGroup (β i)] [∀ i, SMul α (β i)] [∀ i, NormSMulClass α (β i)] :
    NormSMulClass α (Π i, β i) where
  norm_smul r x := by
    simp [nnNorm_def, ← coe_nnNorm, nnNorm_smul, ← NNReal.coe_mul, NNReal.mul_finset_sup]

instance Prod.instNormSMulClass {γ : Type*} [SeminormedAddGroup γ] [SMul α γ] [NormSMulClass α γ] :
    NormSMulClass α (β × γ) where
  norm_smul := fun r ⟨v₁, v₂⟩ ↦ by simp only [smul_def, ← coe_nnNorm, nnNorm_def,
    nnNorm_smul r, ← NNReal.coe_mul, NNReal.mul_sup]

instance ULift.instNormSMulClass : NormSMulClass α (ULift β) where
  norm_smul r v := norm_smul r v.down

end NormSMulClass

section NormSMulClassModule

variable [SeminormedRing α] [SeminormedAddCommGroup β] [Module α β] [NormSMulClass α β]

theorem dist_smul₀ (s : α) (x y : β) : dist (s • x) (s • y) = ‖s‖ * dist x y := by
  simp_rw [dist_eq_norm, (norm_smul s (x - y)).symm, smul_sub]

theorem nnDist_smul₀ (s : α) (x y : β) : nnDist (s • x) (s • y) = ‖s‖₊ * nnDist x y :=
  NNReal.eq <| dist_smul₀ s x y

@[deprecated (since := "2026-11-07")] alias nndist_smul₀ := nnDist_smul₀

theorem edist_smul₀ (s : α) (x y : β) : edist (s • x) (s • y) = ‖s‖₊ • edist x y := by
  simp only [eDist_nnDist, nnDist_smul₀, ENNReal.coe_mul, ENNReal.smul_def, smul_eq_mul]

instance NormSMulClass.toIsBoundedSMul : IsBoundedSMul α β :=
  .of_norm_smul_le fun r x ↦ (norm_smul r x).le

end NormSMulClassModule

section NormedDivisionRing

variable [NormedDivisionRing α] [SeminormedAddGroup β]
variable [MulActionWithZero α β] [IsBoundedSMul α β]

/--
For a normed division ring, a sub-multiplicative norm is actually strictly multiplicative.

This is not an instance as it forms a loop with `NormSMulClass.toIsBoundedSMul`.
-/
lemma NormedDivisionRing.toNormSMulClass : NormSMulClass α β where
  norm_smul r x := by
    by_cases h : r = 0
    · simp [h, zero_smul α x]
    · refine le_antisymm (norm_smul_le r x) ?_
      calc
      ‖r‖ * ‖x‖ = ‖r‖ * ‖r⁻¹ • r • x‖ := by rw [inv_smul_smul₀ h]
      _ ≤ ‖r‖ * (‖r⁻¹‖ * ‖r • x‖) := by gcongr; apply norm_smul_le
      _ = ‖r • x‖ := by rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ (mt norm_eq_zero.1 h), one_mul]

end NormedDivisionRing

section NormedDivisionRingModule
variable [NormedDivisionRing α] [SeminormedAddCommGroup β] [Module α β] [NormSMulClass α β]

theorem Metric.smul_image_ball {s : α} (hs : s ≠ 0) (x : β) (ε : ℝ) :
    (s • ·) '' ball x ε = ball (s • x) (‖s‖ * ε) := by
  ext p
  simp_rw [Set.mem_image, mem_ball]
  constructor
  · rintro ⟨y, h1, rfl⟩
    simpa [dist_smul₀] using mul_lt_mul_of_pos_left h1 (norm_pos_iff.mpr hs)
  · refine fun h ↦ ⟨s⁻¹ • p, ?_, by simp [smul_smul, hs]⟩
    refine lt_of_mul_lt_mul_of_nonneg_left ?_ (norm_nonneg s)
    rw [← dist_smul₀]
    simpa [smul_smul, hs] using h

theorem Metric.smul_image_closedBall {s : α} (hs : s ≠ 0) (x : β) (ε : ℝ) :
    (s • ·) '' closedBall x ε = closedBall (s • x) (‖s‖ * ε) := by
  ext p
  simp_rw [Set.mem_image, mem_closedBall]
  constructor
  · rintro ⟨y, h1, rfl⟩
    simpa [dist_smul₀] using mul_le_mul_of_nonneg_left h1 (norm_nonneg s)
  · refine fun h ↦ ⟨s⁻¹ • p, ?_, by simp [smul_smul, hs]⟩
    refine le_of_mul_le_mul_of_pos_left ?_ (norm_pos_iff.mpr hs)
    rw [← dist_smul₀]
    simpa [smul_smul, hs] using h

theorem Metric.smul_image_sphere {s : α} (hs : s ≠ 0) (x : β) (ε : ℝ) :
    (s • ·) '' sphere x ε = sphere (s • x) (‖s‖ * ε) := by
  simp_rw [← Metric.closedBall_sdiff_ball, Set.image_sdiff (smul_right_injective β hs),
    smul_image_ball hs, smul_image_closedBall hs]

end NormedDivisionRingModule

instance : ENormSMulClass ℝ≥0∞ ℝ≥0∞ where
  eNorm_smul _ _ := rfl

instance : ENormSMulClass ℝ≥0 ℝ≥0∞ where
  eNorm_smul _ _ := rfl

namespace NNReal

section NormSMulClass

variable {E : Type*}

instance instNormSMulClass [Norm E] [SMul ℝ E] [NormSMulClass ℝ E] : NormSMulClass ℝ≥0 E where
  norm_smul r x := by rw [smul_def, norm_smul, norm_eq, norm_eq_coe]

variable [SeminormedAddGroup E] [SMul ℝ E] [NormSMulClass ℝ E]

@[simp]
protected theorem nnNorm_smul (r : ℝ≥0) (x : E) : ‖r • x‖₊ = r * ‖x‖₊ :=
  NNReal.eq <| by simp [norm_smul]

instance instENormSMulClass : ENormSMulClass ℝ≥0 E where
  eNorm_smul r x := by simp [eNorm_eq_nnNorm]

end NormSMulClass

section Module

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E] [NormSMulClass ℝ E]

@[simp]
protected theorem dist_smul (r : ℝ≥0) (x y : E) : dist (r • x) (r • y) = r * dist x y := by
  simp [smul_def, dist_smul₀]

@[simp]
protected theorem nndist_smul (r : ℝ≥0) (x y : E) : nndist (r • x) (r • y) = r * nndist x y :=
  NNReal.eq <| NNReal.dist_smul r x y

@[simp]
protected theorem edist_smul (r : ℝ≥0) (x y : E) : edist (r • x) (r • y) = r * edist x y := by
  simp only [edist_nndist, NNReal.nndist_smul, ENNReal.coe_mul]

end Module

end NNReal
