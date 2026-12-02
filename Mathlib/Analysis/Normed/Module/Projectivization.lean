/-
Copyright (c) 2026 Kadir Sekha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kadir Sekha
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Projectivization

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Real projective space is compact and Hausdorff

`Mathlib.Topology.Algebra.Projectivization` gives `ℙ K V` the quotient topology. Over `ℝ` this file
shows:

* `Projectivization.compactSpace`: `ℙ ℝ V` is compact when `V` is a finite-dimensional normed
  space, being the continuous image of the unit sphere.
* `Projectivization.mk_eq_mk_iff_norm_smul`, `Projectivization.t2Space`: `ℙ ℝ V` is Hausdorff for
  every real normed space `V`, because `[u] = [v]` iff `‖v‖ • u = ± ‖u‖ • v`, a closed condition.
-/

public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Projectivization

section Compact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Real projective space of a finite-dimensional normed space is compact: it is the image of the
unit sphere. -/
instance compactSpace : CompactSpace (ℙ ℝ V) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let f : Metric.sphere (0 : V) 1 → ℙ ℝ V := fun v => mk ℝ v.val (ne_zero_of_mem_unit_sphere v)
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨v, hv, rfl⟩ : ∃ v hv, mk ℝ v hv = p := ⟨p.rep, p.rep_ne_zero, mk_rep p⟩
    refine ⟨⟨‖v‖⁻¹ • v, ?_⟩, (mk_eq_mk_iff' ℝ _ _ _ hv).2 ⟨‖v‖⁻¹, rfl⟩⟩
    simp [norm_smul, hv]
  exact ⟨by rw [← hsurj.range_eq]; exact isCompact_range (continuous_mk continuous_subtypeVal _)⟩

end Compact

section T2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two non-zero vectors span the same line iff `‖v‖ • u = ± ‖u‖ • v`. -/
theorem mk_eq_mk_iff_norm_smul {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    mk ℝ u hu = mk ℝ v hv ↔ ‖v‖ • u = ‖u‖ • v ∨ ‖v‖ • u = -(‖u‖ • v) := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, smul_smul]
    rcases le_total 0 a with ha | ha
    · left
      rw [abs_of_nonneg ha, mul_comm]
    · right
      rw [abs_of_nonpos ha, ← neg_smul]
      congr 1
      ring
  · rintro (h | h)
    · refine ⟨‖u‖ / ‖v‖, ?_⟩
      rw [div_eq_inv_mul, ← smul_smul, ← h, inv_smul_smul₀ hv']
    · refine ⟨-(‖u‖ / ‖v‖), ?_⟩
      rw [div_eq_inv_mul, ← neg_mul, ← smul_smul, neg_smul, ← smul_neg, ← h,
        inv_smul_smul₀ hv']

/-- Real projective space of a normed space is Hausdorff. -/
instance t2Space : T2Space (ℙ ℝ V) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk']
  have : {q : {v : V // v ≠ 0} × {v : V // v ≠ 0} | mk' ℝ q.1 = mk' ℝ q.2} =
      {q | ‖(q.2 : V)‖ • (q.1 : V) = ‖(q.1 : V)‖ • (q.2 : V)} ∪
        {q | ‖(q.2 : V)‖ • (q.1 : V) = -(‖(q.1 : V)‖ • (q.2 : V))} := by
    ext ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact mk_eq_mk_iff_norm_smul hu hv
  rw [this]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))

end T2

end Projectivization
