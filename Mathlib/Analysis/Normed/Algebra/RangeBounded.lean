/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Bornology.MonoidHom

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Monoid homomorphisms with bounded range into seminormed rings

A monoid homomorphism `ρ : M →* A` into a seminormed ring has bounded range if and only if the
norms `‖ρ m‖` are bounded uniformly in `m : M`. This is the general notion
`MonoidHom.IsRangeBounded` from `Mathlib/Topology/Bornology/MonoidHom.lean` applied to the metric
bornology.

## Main statements

* `MonoidHom.isRangeBounded_iff_exists_norm_le`: a monoid homomorphism into a seminormed ring has
  bounded range if and only if the norms of its values are uniformly bounded.
* `MonoidHom.IsRangeBounded.map_continuousAlgHom`: bounded range is preserved by postcomposition
  with continuous algebra homomorphisms.
-/

@[expose] public section

namespace MonoidHom

variable {M A : Type*} [Monoid M] [SeminormedRing A] {ρ : M →* A}

/-- A monoid homomorphism into a seminormed ring has bounded range if and only if the norms of its
values are uniformly bounded. -/
theorem isRangeBounded_iff_exists_norm_le :
    ρ.IsRangeBounded ↔ ∃ C : ℝ, ∀ m, ‖ρ m‖ ≤ C := by
  simp [isRangeBounded_iff, isBounded_iff_forall_norm_le]

alias ⟨IsRangeBounded.exists_norm_le, _⟩ := isRangeBounded_iff_exists_norm_le

namespace IsRangeBounded

theorem of_norm_le {C : ℝ} (h : ∀ m, ‖ρ m‖ ≤ C) : ρ.IsRangeBounded :=
  isRangeBounded_iff_exists_norm_le.2 ⟨C, h⟩

/-- Bounded range is preserved by postcomposition with bounded multiplicative maps, which need not
be linear. -/
theorem map_of_bound {B : Type*} [SeminormedRing B] (hρ : ρ.IsRangeBounded) (f : A →* B) {K : ℝ}
    (hK : 0 ≤ K) (hf : ∀ x, ‖f x‖ ≤ K * ‖x‖) : (f.comp ρ).IsRangeBounded := by
  obtain ⟨C, hC⟩ := hρ.exists_norm_le
  exact of_norm_le fun m ↦ (hf (ρ m)).trans (mul_le_mul_of_nonneg_left (hC m) hK)

/-- Bounded range is preserved by postcomposition with continuous algebra homomorphisms. -/
theorem map_continuousAlgHom {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 A]
    [SeminormedRing B] [NormedAlgebra 𝕜 B] (hρ : ρ.IsRangeBounded) (f : A →A[𝕜] B) :
    ((f : A →* B).comp ρ).IsRangeBounded :=
  hρ.map_of_bound (f : A →* B) (norm_nonneg _) f.toContinuousLinearMap.le_opNorm

end IsRangeBounded

end MonoidHom
