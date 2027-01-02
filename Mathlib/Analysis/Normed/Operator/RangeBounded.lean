/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.Normed.Algebra.RangeBounded
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Monoid homomorphisms with bounded range into continuous linear maps

For a monoid homomorphism `ρ : M →* (E →L[𝕜] E)`, bounded range means that the operator norms
`‖ρ m‖` are bounded uniformly in `m : M`. When `M` is a group this is a uniformly bounded
representation of `M` on `E`.

## Main statements

* `MonoidHom.isRangeBounded_conj_iff`: bounded range is invariant under similarity.
* `MonoidHom.isRangeBounded_iff_forall_exists_norm_le`: a monoid homomorphism into the operators on
  a Banach space has bounded range if and only if all of its orbits are bounded.
-/

@[expose] public section

namespace MonoidHom

variable {𝕜 E F M : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Monoid M]
  {ρ : M →* (E →L[𝕜] E)}

protected theorem IsRangeBounded.conj (hρ : ρ.IsRangeBounded) (e : E ≃L[𝕜] F) :
    ((e.conjContinuousAlgEquiv : (E →L[𝕜] E) →* (F →L[𝕜] F)).comp ρ).IsRangeBounded :=
  hρ.map_continuousAlgHom e.conjContinuousAlgEquiv.toContinuousAlgHom

/-- Bounded range is invariant under similarity. -/
theorem isRangeBounded_conj_iff (e : E ≃L[𝕜] F) :
    ((e.conjContinuousAlgEquiv : (E →L[𝕜] E) →* (F →L[𝕜] F)).comp ρ).IsRangeBounded ↔
      ρ.IsRangeBounded := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  convert h.conj e.symm using 1
  ext m x
  simp

/-- A monoid homomorphism into the operators on a Banach space has bounded range if and only if
all of its orbits are bounded. -/
theorem isRangeBounded_iff_forall_exists_norm_le [CompleteSpace E] :
    ρ.IsRangeBounded ↔ ∀ x, ∃ C : ℝ, ∀ m, ‖ρ m x‖ ≤ C :=
  isRangeBounded_iff_exists_norm_le.trans
    ⟨fun ⟨C, hC⟩ x ↦ ⟨C * ‖x‖, fun m ↦ (ρ m).le_of_opNorm_le (hC m) x⟩, banach_steinhaus⟩

end MonoidHom
