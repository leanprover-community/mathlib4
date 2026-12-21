/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Power bounded operators

A continuous linear map `T : E →L[𝕜] E` is *power bounded* if the norms `‖T ^ n‖` are bounded
uniformly in `n : ℕ`.

## Main definitions

* `ContinuousLinearMap.IsPowerBounded T`: the powers of `T` are uniformly bounded in norm.

## Main statements

* `ContinuousLinearMap.IsPowerBounded.of_norm_le_one`: contractions are power bounded.
* `ContinuousLinearMap.IsPowerBounded.comp`: the composition of two commuting power bounded
  operators is power bounded.
* `ContinuousLinearMap.IsPowerBounded.spectralRadius_le_one`: the spectral radius of a power bounded
  operator on a Banach space is at most one.
* `ContinuousLinearMap.IsPowerBounded.gelfandRadius_le_one`: the Gelfand radius of a power bounded
  operator is at most one.
* `ContinuousLinearMap.IsPowerBounded.of_gelfandRadius_lt_one`: an operator with Gelfand radius less
  than one is power bounded.
* `ContinuousLinearMap.IsPowerBounded.of_spectralRadius_lt_one`: an operator on a complex Banach
  space with spectral radius less than one is power bounded.
* `ContinuousLinearMap.isPowerBounded_iff_forall_exists_norm_le`: an operator on a Banach space is
  power bounded if and only if all of its orbits are bounded.
* `ContinuousLinearMap.isPowerBounded_conj_iff`: power boundedness is invariant under similarity.

-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {S T : E →L[𝕜] E}

/-- A continuous linear map is power bounded if the norms of its powers are uniformly bounded. -/
def IsPowerBounded (T : E →L[𝕜] E) : Prop := ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C

theorem isPowerBounded_iff_isBounded_range :
    IsPowerBounded T ↔ Bornology.IsBounded (Set.range (T ^ · : ℕ → E →L[𝕜] E)) := by
  simp [IsPowerBounded, isBounded_iff_forall_norm_le]

namespace IsPowerBounded

theorem of_norm_le_one (hT : ‖T‖ ≤ 1) : IsPowerBounded T := by
  refine ⟨1, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · exact norm_id_le
  · exact (norm_pow_le' T hn).trans (pow_le_one₀ (norm_nonneg T) hT)

@[simp]
protected theorem zero : IsPowerBounded (0 : E →L[𝕜] E) :=
  of_norm_le_one (by simp)

@[simp]
protected theorem one : IsPowerBounded (1 : E →L[𝕜] E) :=
  of_norm_le_one norm_id_le

protected theorem pow (hT : IsPowerBounded T) (k : ℕ) : IsPowerBounded (T ^ k) := by
  obtain ⟨C, hC⟩ := hT
  exact ⟨C, fun n ↦ by simpa only [← pow_mul] using hC (k * n)⟩

protected theorem mul (hS : IsPowerBounded S) (hT : IsPowerBounded T) (hST : Commute S T) :
    IsPowerBounded (S * T) := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨D, hD⟩ := hT
  refine ⟨C * D, fun n ↦ ?_⟩
  rw [hST.mul_pow]
  exact norm_mul_le_of_le (hC n) (hD n)

protected theorem comp (hS : IsPowerBounded S) (hT : IsPowerBounded T) (hST : Commute S T) :
    IsPowerBounded (S ∘L T) :=
  hS.mul hT hST

protected theorem smul {c : 𝕜} (hT : IsPowerBounded T) (hc : ‖c‖ ≤ 1) :
    IsPowerBounded (c • T) := by
  obtain ⟨C, hC⟩ := hT
  refine ⟨C, fun n ↦ ?_⟩
  rw [smul_pow, norm_smul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg c) hc)).trans (hC n)

protected theorem conj (hT : IsPowerBounded T) (e : E ≃L[𝕜] F) :
    IsPowerBounded (e.conjContinuousAlgEquiv T) := by
  obtain ⟨C, hC⟩ := hT
  refine ⟨‖(e : E →L[𝕜] F)‖ * (C * ‖(e.symm : F →L[𝕜] E)‖), fun n ↦ ?_⟩
  rw [← map_pow, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  grw [opNorm_comp_le, opNorm_comp_le, hC n]

theorem gelfandRadius_le_one (hT : IsPowerBounded T) : gelfandRadius T ≤ 1 := by
  obtain ⟨C, hC⟩ := hT
  exact gelfandRadius_le_of_bound zero_le_one (C := C) (by simpa using hC)

theorem of_gelfandRadius_lt_one (hT : gelfandRadius T < 1) : IsPowerBounded T := by
  obtain ⟨C, -, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hT
  exact ⟨C, by simpa using hC⟩

end IsPowerBounded

/-- Power boundedness is invariant under similarity. -/
theorem isPowerBounded_conj_iff (e : E ≃L[𝕜] F) :
    IsPowerBounded (e.conjContinuousAlgEquiv T) ↔ IsPowerBounded T :=
  ⟨fun h ↦ by simpa [← ContinuousLinearEquiv.symm_conjContinuousAlgEquiv] using h.conj e.symm,
    fun h ↦ h.conj e⟩

/-- Power boundedness is invariant under powers. -/
theorem isPowerBounded_pow_iff {k : ℕ} (hk : k ≠ 0) :
    IsPowerBounded (T ^ k) ↔ IsPowerBounded T := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C * ∑ i ∈ Finset.range k, ‖T ^ i‖, fun n ↦ ?_⟩, fun h ↦ h.pow k⟩
  have hr : ‖T ^ (n % k)‖ ≤ ∑ i ∈ Finset.range k, ‖T ^ i‖ :=
    Finset.single_le_sum (f := fun i ↦ ‖T ^ i‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (n.mod_lt (Nat.pos_of_ne_zero hk)))
  calc ‖T ^ n‖ = ‖(T ^ k) ^ (n / k) * T ^ (n % k)‖ := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≤ C * ∑ i ∈ Finset.range k, ‖T ^ i‖ := norm_mul_le_of_le (hC _) hr

/-- Power boundedness is equivalent to having bounded orbits. -/
theorem isPowerBounded_iff_forall_exists_norm_le [CompleteSpace E] :
    IsPowerBounded T ↔ ∀ x, ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) x‖ ≤ C :=
  ⟨fun ⟨C, hC⟩ x ↦ ⟨C * ‖x‖, fun n ↦ (T ^ n).le_of_opNorm_le (hC n) x⟩, banach_steinhaus⟩

end Seminormed

/-- The spectral radius of a power bounded operator on a Banach space is at most one. -/
theorem IsPowerBounded.spectralRadius_le_one [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {T : E →L[𝕜] E} (hT : IsPowerBounded T) : spectralRadius 𝕜 T ≤ 1 :=
  (spectralRadius_le_gelfandRadius 𝕜 T).trans (ENNReal.ofReal_le_one.mpr hT.gelfandRadius_le_one)

/-- An operator on a complex Banach space with spectral radius less than one is power bounded. -/
-- This fails over `ℝ`: the matrix `!![0, -2; 2, 0]` has empty real spectrum, but its powers are
-- unbounded. It also fails for spectral radius equal to one: the powers of the matrix
-- `!![1, 1; 0, 1]` are unbounded.
theorem IsPowerBounded.of_spectralRadius_lt_one [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hT : spectralRadius ℂ T < 1) : IsPowerBounded T :=
  .of_gelfandRadius_lt_one <| by
    rwa [spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one] at hT

end ContinuousLinearMap
