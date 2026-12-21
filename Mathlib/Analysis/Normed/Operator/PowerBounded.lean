/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.Normed.Algebra.PowerBounded
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Power bounded operators

A continuous linear map `T : E →L[𝕜] E` is *power bounded* if the norms `‖T ^ n‖` are bounded
uniformly in `n : ℕ`.

This is a specifial case of power boundedness for seminormed rings; the general theory of which
can be found in `Mathlib/Analysis/Normed/Algebra/PowerBounded.lean`.

## Main statements

* `IsPowerBounded.comp`: the composition of two commuting power bounded operators is power bounded.
* `ContinuousLinearMap.isPowerBounded_iff_forall_exists_norm_le`: an operator on a Banach space is
  power bounded if and only if all of its orbits are bounded.
* `ContinuousLinearMap.isPowerBounded_conj_iff`: power boundedness is invariant under similarity.
-/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {S T : E →L[𝕜] E}

open ContinuousLinearMap in
protected theorem IsPowerBounded.conj (hT : IsPowerBounded T) (e : E ≃L[𝕜] F) :
    IsPowerBounded (e.conjContinuousAlgEquiv T) := by
  obtain ⟨C, hC⟩ := hT
  refine ⟨‖(e : E →L[𝕜] F)‖ * (C * ‖(e.symm : F →L[𝕜] E)‖), fun n ↦ ?_⟩
  rw [← map_pow, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  grw [opNorm_comp_le, opNorm_comp_le, hC n]

protected theorem IsPowerBounded.comp (hS : IsPowerBounded S) (hT : IsPowerBounded T)
    (hST : Commute S T) : IsPowerBounded (S ∘L T) :=
  hS.mul hT hST

namespace ContinuousLinearMap

/-- Power boundedness is invariant under similarity. -/
theorem isPowerBounded_conj_iff (e : E ≃L[𝕜] F) :
    IsPowerBounded (e.conjContinuousAlgEquiv T) ↔ IsPowerBounded T :=
  ⟨fun h ↦ by simpa [← ContinuousLinearEquiv.symm_conjContinuousAlgEquiv] using h.conj e.symm,
    fun h ↦ h.conj e⟩

/-- Power boundedness is equivalent to having uniformly bounded orbits. -/
theorem isPowerBounded_iff_forall_exists_norm_le [CompleteSpace E] :
    IsPowerBounded T ↔ ∀ x, ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) x‖ ≤ C :=
  ⟨fun ⟨C, hC⟩ x ↦ ⟨C * ‖x‖, fun n ↦ (T ^ n).le_of_opNorm_le (hC n) x⟩, banach_steinhaus⟩

end ContinuousLinearMap
