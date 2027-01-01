/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.Normed.Algebra.PowerBounded
public import Mathlib.Analysis.Normed.Operator.RangeBounded

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Power bounded operators

A continuous linear map `T : E →L[𝕜] E` is *power bounded* if the norms `‖T ^ n‖` are bounded
uniformly in `n : ℕ`.

This is a special case of power boundedness for seminormed rings see
`Mathlib/Analysis/Normed/Algebra/PowerBounded.lean`.

## Main statements

* `IsPowerBounded.comp`: the composition of two commuting power bounded operators is power bounded.
* `ContinuousLinearMap.isPowerBounded_iff_forall_exists_norm_le`: an operator on a Banach space is
  power bounded if and only if all of its orbits are bounded.
* `ContinuousLinearMap.isPowerBounded_conj_iff`: power boundedness is invariant under similarity.
-/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {S T : E →L[𝕜] E}

protected theorem IsPowerBounded.conj (hT : IsPowerBounded T) (e : E ≃L[𝕜] F) :
    IsPowerBounded (e.conjContinuousAlgEquiv T) :=
  hT.map_continuousAlgHom e.conjContinuousAlgEquiv.toContinuousAlgHom

protected theorem IsPowerBounded.comp (hS : IsPowerBounded S) (hT : IsPowerBounded T)
    (hST : Commute S T) : IsPowerBounded (S ∘L T) :=
  hS.mul hT hST

namespace ContinuousLinearMap

/-- Power boundedness is invariant under similarity. -/
theorem isPowerBounded_conj_iff (e : E ≃L[𝕜] F) :
    IsPowerBounded (e.conjContinuousAlgEquiv T) ↔ IsPowerBounded T := by
  simp_rw [isPowerBounded_iff_isRangeBounded_powersHom, ← MonoidHom.comp_powersHom,
    MonoidHom.isRangeBounded_conj_iff]

/-- Power boundedness is equivalent to having uniformly bounded orbits. -/
theorem isPowerBounded_iff_forall_exists_norm_le [CompleteSpace E] :
    IsPowerBounded T ↔ ∀ x, ∃ C : ℝ, ∀ n : ℕ, ‖(T ^ n) x‖ ≤ C := by
  rw [isPowerBounded_iff_isRangeBounded_powersHom,
    MonoidHom.isRangeBounded_iff_forall_exists_norm_le]
  simp

end ContinuousLinearMap
