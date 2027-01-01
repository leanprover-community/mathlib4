/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.Path

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Absolutely continuous paths

We say that a path `γ : Path x y` in a (pseudo)metric space is *absolutely continuous*,
if `γ.extend` is absolutely continuous on `[0, 1]`.
In this file we define this predicate and prove that it is preserved by operations on paths.

## Main definitions

- `Path.AbsolutelyContinuous`: the predicate saying that a path is absolutely continuous.

## Main results

- `Path.AbsolutelyContinuous.symm`, `Path.AbsolutelyContinuous.trans`:
  the reverse of an absolutely continuous path and the concatenation of two such paths
  are absolutely continuous.

- `Path.AbsolutelyContinuous.reparam`: a reparametrization of an absolutely continuous path
  by a monotone absolutely continuous function is absolutely continuous.

- `Path.AbsolutelyContinuous.boundedVariationOn`: an absolutely continuous path
  has bounded variation.

- `Path.AbsolutelyContinuous.ae_differentiableAt`: an absolutely continuous path
  in a finite dimensional space is differentiable a.e. on `[0, 1]`.
-/

@[expose] public section

open MeasureTheory Set
open scoped unitInterval

namespace Path

variable {X : Type*} [PseudoMetricSpace X] {x y z : X}

/-- A path is *absolutely continuous*, if its extension to the real line
is absolutely continuous on `[0, 1]`. -/
protected def AbsolutelyContinuous (γ : Path x y) : Prop :=
  AbsolutelyContinuousOnInterval γ.extend 0 1

theorem absolutelyContinuous_iff {γ : Path x y} :
    γ.AbsolutelyContinuous ↔ AbsolutelyContinuousOnInterval γ.extend 0 1 :=
  .rfl

namespace AbsolutelyContinuous

theorem absolutelyContinuousOnInterval {γ : Path x y} (h : γ.AbsolutelyContinuous) :
    AbsolutelyContinuousOnInterval γ.extend 0 1 :=
  h

/-- The constant path is absolutely continuous. -/
@[simp]
protected theorem refl (x : X) : (Path.refl x).AbsolutelyContinuous := by
  rw [absolutelyContinuous_iff, refl_extend]
  exact (LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval

/-- If a path is absolutely continuous, then so is the reversed path. -/
protected theorem symm {γ : Path x y} (h : γ.AbsolutelyContinuous) :
    γ.symm.AbsolutelyContinuous := by
  have hφ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t) 0 1 :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (uIcc 0 1) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have := h.absolutelyContinuousOnInterval.comp_antitoneOn hφ
    (fun s _ t _ hst ↦ by linarith) hmaps
  rwa [absolutelyContinuous_iff, Path.extend_symm]

/-- The concatenation of two absolutely continuous paths is absolutely continuous. -/
protected theorem trans {γ₁ : Path x y} {γ₂ : Path y z}
    (h₁ : γ₁.AbsolutelyContinuous) (h₂ : γ₂.AbsolutelyContinuous) :
    (γ₁.trans γ₂).AbsolutelyContinuous := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hI₁ : uIcc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) := uIcc_of_le (by norm_num)
  have hI₂ : uIcc (1 / 2 : ℝ) 1 = Icc (1 / 2) 1 := uIcc_of_le (by norm_num)
  have hφ₁ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 2 * t) 0 (1 / 2) :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hφ₂ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 2 * t - 1) (1 / 2) 1 :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have H₁ := h₁.absolutelyContinuousOnInterval.comp_monotoneOn hφ₁
    (fun s _ t _ hst ↦ by linarith) <| by
      rw [hI, hI₁]
      exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have H₂ := h₂.absolutelyContinuousOnInterval.comp_monotoneOn hφ₂
    (fun s _ t _ hst ↦ by linarith) <| by
      rw [hI, hI₂]
      exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine AbsolutelyContinuousOnInterval.trans (H₁.congr fun t ht ↦ ?_) (H₂.congr fun t ht ↦ ?_)
  · rw [hI₁] at ht
    exact (Path.extend_trans_of_le_half _ _ ht.2).symm
  · rw [hI₂] at ht
    exact (Path.extend_trans_of_half_le _ _ ht.1).symm

/-- A reparametrization of an absolutely continuous path
by a monotone absolutely continuous function is absolutely continuous. -/
protected theorem reparam {γ : Path x y} (h : γ.AbsolutelyContinuous) {f : I → I}
    (hf : AbsolutelyContinuousOnInterval (IccExtend zero_le_one f) 0 1) (hmono : Monotone f)
    (hfc : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    (γ.reparam f hfc hf₀ hf₁).AbsolutelyContinuous := by
  have hf' := (LipschitzWith.subtypeVal I).comp_absolutelyContinuousOnInterval hf
  have := h.absolutelyContinuousOnInterval.comp_monotoneOn hf'
    (fun s _ t _ hst ↦ hmono.IccExtend _ hst) fun t _ ↦ by
      rw [uIcc_of_le zero_le_one]
      exact Subtype.property _
  exact this.congr fun t _ ↦ γ.extend_extends' _

/-- An absolutely continuous path has bounded variation. -/
theorem boundedVariationOn {γ : Path x y} (h : γ.AbsolutelyContinuous) :
    BoundedVariationOn γ.extend I := by
  rw [show I = uIcc 0 1 from (uIcc_of_le zero_le_one).symm]
  exact h.absolutelyContinuousOnInterval.boundedVariationOn

/-- An absolutely continuous path in a finite dimensional space
is differentiable a.e. on `[0, 1]`. -/
theorem ae_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : E} {γ : Path a b} (h : γ.AbsolutelyContinuous) :
    ∀ᵐ t, t ∈ I → DifferentiableAt ℝ γ.extend t := by
  rw [show I = uIcc 0 1 from (uIcc_of_le zero_le_one).symm]
  exact h.absolutelyContinuousOnInterval.ae_differentiableAt

end AbsolutelyContinuous

/-- A path is absolutely continuous iff the reversed path is absolutely continuous. -/
@[simp]
theorem absolutelyContinuous_symm {γ : Path x y} :
    γ.symm.AbsolutelyContinuous ↔ γ.AbsolutelyContinuous :=
  ⟨fun h ↦ by simpa only [Path.symm_symm] using h.symm, .symm⟩

end Path
