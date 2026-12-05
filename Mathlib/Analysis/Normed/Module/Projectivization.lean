/-
Copyright (c) 2026 Kadir Sekha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kadir Sekha
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Projectivization

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Projective space is compact and Hausdorff

`Mathlib.Topology.Algebra.Projectivization` gives `ℙ K V` the quotient topology. This file shows:

* `Projectivization.compactSpace`: `ℙ 𝕜 V` is compact when `V` is a finite-dimensional Hausdorff
  topological vector space over a locally compact nontrivially normed field `𝕜`, being the
  continuous image of a compact annulus in `𝕜ⁿ ≃L[𝕜] V`.
* `Projectivization.mk_eq_mk_iff_forall_dual`, `Projectivization.t2Space`: `ℙ K V` is Hausdorff
  when continuous linear forms separate points of `V`, because `[u] = [v]` iff
  `f u * g v = f v * g u` for all continuous linear forms `f, g`, a closed condition.
* `Projectivization.mk_eq_mk_iff_norm_smul`: over `ℝ`, `[u] = [v]` iff `‖v‖ • u = ± ‖u‖ • v`.
-/

public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Projectivization

section Compact

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V]

/-- Projective space of a finite-dimensional Hausdorff topological vector space over a locally
compact field is compact. -/
instance compactSpace : CompactSpace (ℙ 𝕜 V) := by
  have := ProperSpace.of_locallyCompactSpace 𝕜 (E := 𝕜)
  let W := Fin (Module.finrank 𝕜 V) → 𝕜
  let e : W ≃L[𝕜] V := (LinearEquiv.ofFinrankEq W V (by simp [W])).toContinuousLinearEquiv
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  let S : Set W := Metric.closedBall 0 1 ∩ {x | ‖c‖⁻¹ ≤ ‖x‖}
  have : CompactSpace S := isCompact_iff_compactSpace.1 <|
    (isCompact_closedBall 0 1).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have h0 (w : S) : e w ≠ 0 := e.map_ne_zero_iff.2 <|
    norm_pos_iff.1 <| (inv_pos.2 <| one_pos.trans hc).trans_le w.property.2
  refine Function.Surjective.compactSpace (f := fun w : S ↦ mk 𝕜 (e w) (h0 w)) (by fun_prop)
    fun p ↦ ?_
  induction p using ind with | h v hv
  obtain ⟨d, -, h1, h2, -⟩ := rescale_to_shell hc one_pos (e.symm.map_ne_zero_iff.2 hv)
  exact ⟨⟨d • e.symm v, mem_closedBall_zero_iff.2 h1.le, by simpa using h2⟩,
    (mk_eq_mk_iff' 𝕜 _ _ _ hv).2 ⟨d, by simp⟩⟩

end Compact

section T2

variable {K V : Type*} [Field K] [TopologicalSpace K] [AddCommGroup V] [TopologicalSpace V]
  [Module K V] [SeparatingDual K V]

/-- Two non-zero vectors span the same line iff all `2 × 2` minors formed with continuous linear
forms vanish. -/
theorem mk_eq_mk_iff_forall_dual {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    mk K u hu = mk K v hv ↔ ∀ f g : StrongDual K V, f u * g v = f v * g u := by
  rw [mk_eq_mk_iff']
  refine ⟨by rintro ⟨a, rfl⟩ f g; simp only [map_smul, smul_eq_mul]; ring, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := K) hv
  refine ⟨g u / g v, (SeparatingDual.eq_iff_forall_dual_eq (R := K)).2 fun f ↦ ?_⟩
  simp only [map_smul, smul_eq_mul]
  field_simp
  linear_combination -h f g

/-- Projective space is Hausdorff when continuous linear forms separate points. -/
instance t2Space [ContinuousMul K] [T2Space K] [ContinuousConstSMul K V] : T2Space (ℙ K V) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk']
  simp_rw [mk'_eq_mk, mk_eq_mk_iff_forall_dual, ofPred_forall]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun g ↦ isClosed_eq (by fun_prop) (by fun_prop)

end T2

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two non-zero vectors span the same line iff `‖v‖ • u = ± ‖u‖ • v`. -/
theorem mk_eq_mk_iff_norm_smul {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    mk ℝ u hu = mk ℝ v hv ↔ ‖v‖ • u = ‖u‖ • v ∨ ‖v‖ • u = -(‖u‖ • v) := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, smul_smul, ← neg_smul]
    rcases abs_choice a with ha | ha <;> rw [ha] <;> [left; right] <;> congr 1 <;> ring
  · rintro (h | h)
    · refine ⟨‖u‖ / ‖v‖, ?_⟩
      rw [div_eq_inv_mul, ← smul_smul, ← h, inv_smul_smul₀ hv']
    · refine ⟨-(‖u‖ / ‖v‖), ?_⟩
      rw [div_eq_inv_mul, ← neg_mul, ← smul_smul, neg_smul, ← smul_neg, ← h,
        inv_smul_smul₀ hv']

end Real

end Projectivization
