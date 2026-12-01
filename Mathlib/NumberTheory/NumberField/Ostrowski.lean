/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Ostrowski

import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Ostrowski's Theorem for number fields

Ostrowski's Theorem for number fields:
every nontrivial absolute value on `K` is equivalent to either a `v`-adic absolute value for some
`v : HeightOneSpectrum (𝓞 K)` or to an archimedean absolute value induced by an embedding of `K`
into `ℂ`. This file proves the archimedean case.

## Main results

- `NumberField.existsUnique_infinitePlace_isEquiv`: every archimedean absolute value on a number
  field `K` is equivalent to the absolute value of a unique infinite place of `K`.
- `NumberField.exists_complexEmbedding_rpow_eq`: every archimedean absolute value `v` on a number
  field `K` is of the form `v x = ‖σ x‖ ^ t` for some embedding `σ : K →+* ℂ` and some `0 < t`.

## Tags

absolute value, number field, Ostrowski's Theorem
-/

@[expose] public section

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section Archimedean

open Polynomial in
/-- For an absolute value `v` whose restriction to `ℚ` is equivalent to the usual absolute value,
`v x` is uniformly bounded when all complex conjugates of `x` lie in the closed unit disk. -/
lemma bddAbove_image_of_norm_le_one {v : AbsoluteValue K ℝ}
    (hQ : v.under ℚ ≈ Rat.AbsoluteValue.real) :
    BddAbove (v '' {x | ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 1}) := by
  let C := (Module.finrank ℚ K).choose (Module.finrank ℚ K / 2)
  refine ⟨v C + 1, Set.forall_mem_image.mpr fun x hx ↦ ?_⟩
  let p := (minpoly ℚ x).map (algebraMap ℚ (WithAbs v))
  have hm : p.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  -- Bounds on the complex conjugates bound the coefficients; equivalence on `ℚ`
  -- transfers these bounds to `v`.
  have hc (i : ℕ) : ‖p.coeff i‖ ≤ v C := by
    simpa [p, -map_natCast, -eq_ratCast, WithAbs.algebraMap_right_apply, WithAbs.norm_toAbs_eq,
      ← AbsoluteValue.under_apply, ← map_natCast (algebraMap ℚ K) C, hQ.le_iff_le,
      ← Rat.norm_cast_real] using Embeddings.coeff_bdd_of_norm_le hx i
  -- The minimal polynomial vanishes at `x`; transport this root to `WithAbs v`.
  have hr : p.IsRoot (WithAbs.toAbs v x) := by
    simp [p, IsRoot, eval_map, ← aeval_def,
      -WithAbs.algEquiv_symm_apply, ← WithAbs.algEquiv_symm_apply (R := ℚ),
      aeval_algHom_apply]
  -- The polynomial is monic, so Cauchy's root bound is at most `v C + 1`.
  have hb : (p.cauchyBound : ℝ) ≤ v C + 1 := by
    rw [cauchyBound, hm.leadingCoeff, nnNorm_one, div_one, NNReal.coe_add,
      NNReal.coe_one, add_le_add_iff_right, ← Real.le_toNNReal_iff_coe_le (v.nonneg _)]
    exact Finset.sup_le fun i _ ↦ (Real.le_toNNReal_iff_coe_le (v.nonneg _)).mpr (hc i)
  exact (NNReal.coe_lt_coe.mpr (hr.norm_lt_cauchyBound hm.ne_zero)).trans_le hb |>.le

/-- Every archimedean absolute value on a number field is equivalent to the absolute value
associated to a complex embedding. -/
theorem exists_infinitePlace_isEquiv (v : AbsoluteValue K ℝ) (hv : ¬ IsNonarchimedean v) :
    ∃ w : InfinitePlace K, v ≈ w.val := by
  have hQ := Rat.AbsoluteValue.under_isEquiv_real_of_not_isNonarchimedean hv
  have hv₁ : v.IsNontrivial := ⟨2, two_ne_zero, ne_of_gt <| by
    simp [-eq_ratCast, ← map_ofNat (algebraMap ℚ K) 2, ← AbsoluteValue.under_apply, hQ.one_lt_iff]⟩
  by_contra! h
  -- The family consisting of `v` (at `none`) and all infinite places.
  let u (o : Option (InfinitePlace K)) : AbsoluteValue K ℝ := o.elim v (·.val)
  have hu (o : Option (InfinitePlace K)) : (u o).IsNontrivial := o.rec hv₁ (·.isNontrivial)
  have hp : Pairwise fun o o' ↦ ¬ (u o).IsEquiv (u o') := by
    rintro (_ | w) (_ | w') hne he
    exacts [hne rfl, h w' he, h w he.symm, hne congr(some $(InfinitePlace.eq_iff_isEquiv.mpr he))]
  -- `a` is large at `v` and small at all infinite places, so its powers contradict the bound `B`.
  obtain ⟨a, ha, hall⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv hu hp none
  obtain ⟨B, hB⟩ := bddAbove_image_of_norm_le_one hQ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B ha
  refine (hn.trans_le <| hB ⟨a ^ n, fun σ ↦ ?_, map_pow v a n⟩).false
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hall (some (.mk σ)) (by simp)).le

/-- **Ostrowski's Theorem, archimedean case**: every archimedean absolute value on a number
field `K` is equivalent to the absolute value of a unique infinite place of `K`. -/
theorem existsUnique_infinitePlace_isEquiv (v : AbsoluteValue K ℝ) (hv : ¬ IsNonarchimedean v) :
    ∃! w : InfinitePlace K, v ≈ w.val := by
  obtain ⟨w, hw⟩ := exists_infinitePlace_isEquiv v hv
  -- Two candidates are equivalent through `v`; equivalent infinite places are equal.
  exact ⟨w, hw, fun w' hw' ↦ InfinitePlace.eq_iff_isEquiv.mpr (hw'.symm.trans hw)⟩

/-- **Ostrowski's Theorem, archimedean case**: every archimedean absolute value `v` on a number
  field `K` is of the form `v x = ‖σ x‖ ^ t` for some embedding `σ : K →+* ℂ` and some `0 < t`. -/
theorem exists_complexEmbedding_rpow_eq (v : AbsoluteValue K ℝ) (hv : ¬ IsNonarchimedean v) :
    ∃ σ : K →+* ℂ, ∃ (t : ℝ), 0 < t ∧ ∀ x : K, v x = ‖σ x‖ ^ t := by
  obtain ⟨w, hw⟩ := exists_infinitePlace_isEquiv v hv
  obtain ⟨t, ht, h⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hw.symm
  refine ⟨w.embedding, t, ht, fun x ↦ ?_⟩
  grind [InfinitePlace.norm_embedding_eq, InfinitePlace.coe_apply]

end Archimedean

end NumberField
