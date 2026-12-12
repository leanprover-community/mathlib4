/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Ostrowski

import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.SInteger

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Ostrowski's Theorem for number fields

Ostrowski's Theorem for number fields:
every nontrivial absolute value on `K` is equivalent to either a `v`-adic absolute value for some
`v : HeightOneSpectrum (𝓞 K)` or to an archimedean absolute value induced by an embedding of `K`
into `ℂ`.

## Main results

- `NumberField.exists_heightOneSpectrum_eq_adicAbv`: A nontrivial non-archimedean absolute value on
  a number field is equal to a `v`-adic absolute value for a unique `v : HeightOneSpectrum (𝓞 K)`
  and a suitable base.
- `NumberField.exists_heightOneSpectrum_equiv_adicAbv`: A nontrivial non-archimedean absolute value
  on a number field is equivalent to the `v`-adic absolute value `adicAbv K v` for a unique
  `v : HeightOneSpectrum (𝓞 K)`.
- `NumberField.existsUnique_finitePlace_isEquiv`: A nontrivial non-archimedean absolute value on a
  number field is equivalent to a unique finite place `w : FinitePlace K`.
- `NumberField.existsUnique_infinitePlace_isEquiv`: every archimedean absolute value on a number
  field `K` is equivalent to the absolute value of a unique infinite place of `K`.
- `NumberField.exists_complexEmbedding_rpow_eq`: every archimedean absolute value `v` on a number
  field `K` is of the form `v x = ‖σ x‖ ^ t` for some embedding `σ : K →+* ℂ` and some
  `t ∈ (0, 1]`.
- `NumberField.existsUnique_infinitePlace_or_finitePlace_isEquiv`: every nontrivial absolute value
  on a number field `K` is equivalent to the absolute value of a unique infinite place or of a
  unique finite place of `K`.

## References

* {cite "conradnumbfield"}[K. Conrad, _Ostrowski for number fields_]

## Tags

absolute value, number field, Ostrowski's Theorem
-/

@[expose] public section

section Non_archimedean

/-!
### The non-archimedean case

Every nontrivial non-archimedean absolute value on `K` is equivalent to a `v`-adic absolute value
for some `v : HeightOneSpectrum (𝓞 K)`. -/

open Finset Polynomial in
/-- An element that is integral over a ring whose image lies in the closed unit ball of a
non-archimedean absolute value lies in the closed unit ball as well. -/
lemma IsNonarchimedean.apply_le_one_of_isIntegral {R K : Type*} [CommRing R] [CommRing K]
    [Nontrivial K] [Algebra R K] {f : AbsoluteValue K ℝ} (hf : IsNonarchimedean f)
    (hR : ∀ r, f (algebraMap R K r) ≤ 1) {x : K} (hx : IsIntegral R x) : f x ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  by_contra! h
  suffices f (∑ i ∈ range (p.natDegree + 1), (algebraMap R K) (p.coeff i) * x ^ i) =
      f ((algebraMap R K) (p.coeff p.natDegree) * x ^ p.natDegree) by
    refine (pow_pos (one_pos.trans h) p.natDegree).ne ?_
    simpa [← eval₂_eq_sum_range, hpx, hp.coeff_natDegree] using this
  refine hf.apply_sum_eq_of_lt (fun i ↦ algebraMap R K (p.coeff i) * x ^ i) (map_neg_eq_map f)
    (self_mem_range_succ p.natDegree) fun j hj hjn ↦ ?_
  simp only [map_mul, map_pow, hp.coeff_natDegree, map_one, one_mul]
  exact (mul_le_of_le_one_left (by positivity) (hR _)).trans_lt (pow_lt_pow_right₀ h (by grind))

variable {K : Type*} [Field K]
variable {f : AbsoluteValue K ℝ} (hfna : IsNonarchimedean f) (hf_nontriv : f.IsNontrivial)

include hfna in
open NumberField in
/-- Algebraic integers are contained in the closed unit ball of a non-archimedean absolute value. -/
lemma RingOfIntegers.absoluteValue_le_one (x : 𝓞 K) : f x ≤ 1 :=
  hfna.apply_le_one_of_isIntegral
    (fun _ ↦ by simpa using hfna.apply_intCast_le_one (map_zero_le f 1) (map_one f) f.map_neg)
    x.isIntegral_coe

namespace NumberField

open IsDedekindDomain HeightOneSpectrum WithZeroMulInt NNReal

variable [NumberField K]

/-- If the `v`-adic absolute value of `α` is at most one, then `α` can be written as a quotient of
algebraic integers with denominator a `v`-adic unit. -/
lemma exists_num_denom_of_adicAbv_eq_one {α : K} {v : HeightOneSpectrum (𝓞 K)}
    {b : ℝ≥0} (hb : 1 < b) (h_abs : v.adicAbv hb α ≤ 1) :
    ∃ x y : 𝓞 K, α = x / y ∧ v.adicAbv hb (y : K) = 1 := by
  let S : Set (HeightOneSpectrum (𝓞 K)) := {v}ᶜ
  let γ : S.integer K := ⟨α, fun _ _ ↦ by simp_all [S, (toNNReal_le_one_iff hb).mp h_abs]⟩
  obtain ⟨⟨x, y, hy_away, hy_nzd⟩, h⟩ := IsLocalization.surj (Localization.submonoid S) γ
  refine ⟨x, y, ?_, by simpa [adicAbv_coe_eq_one_iff, S] using hy_away⟩
  rw [eq_div_iff <| IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy_nzd]
  exact Subtype.ext_iff.mp h

include hfna

include hf_nontriv in
/-- The open unit ball in `𝓞 K` is a non-zero prime ideal of `𝓞 K`. -/
def heightOneSpectrumOfAbsoluteValue : HeightOneSpectrum (𝓞 K) where
  asIdeal := {
    carrier := {a | f a < 1}
    add_mem' ha hb := (hfna _ _).trans_lt (max_lt ha hb)
    zero_mem' := by simp
    smul_mem' c _ hx := by
      simpa using (mul_le_of_le_one_left (apply_nonneg f _)
        (RingOfIntegers.absoluteValue_le_one hfna c)).trans_lt hx
  }
  isPrime := by
    simp_rw [Ideal.isPrime_iff, Ideal.ne_top_iff_one, ← Submodule.mem_carrier']
    refine ⟨by simp, fun {x} {y} ↦ ?_⟩
    contrapose!
    simpa using one_le_mul_of_one_le_of_one_le
  ne_bot := by
    simp_rw [Submodule.ne_bot_iff, ← Submodule.mem_carrier', Set.mem_ofPred_eq]
    obtain ⟨a, ha, hfa⟩ := hf_nontriv
    obtain ⟨c, b, h, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
    by_cases hfb : f b < 1
    · exact ⟨b, hfb, nonZeroDivisors.ne_zero h⟩
    grind [map_inv₀, RingOfIntegers.absoluteValue_le_one]

include hf_nontriv

@[simp]
lemma mem_heightOneSpectrumOfAbsoluteValue {x : 𝓞 K} :
    x ∈ (heightOneSpectrumOfAbsoluteValue hfna hf_nontriv).asIdeal ↔ f x < 1 :=
  Iff.rfl

lemma notMem_heightOneSpectrumOfAbsoluteValue {x : 𝓞 K} :
    x ∉ (heightOneSpectrumOfAbsoluteValue hfna hf_nontriv).asIdeal ↔ f x = 1 := by
  rw [mem_heightOneSpectrumOfAbsoluteValue, not_lt]
  exact ⟨(RingOfIntegers.absoluteValue_le_one hfna x).antisymm, ge_of_eq⟩

/-- A nontrivial non-archimedean absolute value `f` is `1` on the units of the `v`-adic absolute
value, where `v` is `NumberField.heightOneSpectrumOfAbsoluteValue`. -/
lemma apply_eq_one_of_adicAbv_eq_one {b : ℝ≥0} (hb : 1 < b) {x : K}
    (hx : (heightOneSpectrumOfAbsoluteValue hfna hf_nontriv).adicAbv hb x = 1) : f x = 1 := by
  obtain ⟨y, z, rfl, hz⟩ := exists_num_denom_of_adicAbv_eq_one hb hx.le
  have hy : (heightOneSpectrumOfAbsoluteValue hfna hf_nontriv).adicAbv hb (y : K) = 1 := by
    simpa [hz] using hx
  rw [adicAbv_coe_eq_one_iff, notMem_heightOneSpectrumOfAbsoluteValue] at hy hz
  simp [hy, hz]

/-- **Ostrowski's Theorem, non-archimedean case** A nontrivial non-archimedean absolute value on a
number field is equal to a `v`-adic absolute value attached to a unique
`v : HeightOneSpectrum (𝓞 K)` and for some base `b`. -/
theorem exists_heightOneSpectrum_eq_adicAbv :
    ∃! P : HeightOneSpectrum (𝓞 K), ∃ b, ∃ hb : 1 < b, f = adicAbv P hb := by
  let P := heightOneSpectrumOfAbsoluteValue hfna hf_nontriv
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  have hπv_ne : P.valuation K π ≠ 0 := by simp [valuation_of_algebraMap, hπ]
  have hπ_pos : 0 < f π := f.pos ((P.valuation K).ne_zero_iff.mp hπv_ne)
  let b : ℝ≥0 := ⟨(f π)⁻¹, by positivity⟩
  have hb : 1 < b := by
    apply_mod_cast (one_lt_inv₀ hπ_pos).2
    simp [P, ← mem_heightOneSpectrumOfAbsoluteValue hfna hf_nontriv,
      ← intValuation_lt_one_iff_mem, hπ]
  refine ⟨P, ⟨b, hb, P.eq_adicAbv_of_apply_uniformizer hb
    (fun _ ↦ apply_eq_one_of_adicAbv_eq_one hfna hf_nontriv hb) hπ (inv_inv _).symm⟩, ?_⟩
  rintro Q ⟨_, hc, rfl⟩
  ext x
  exact (adicAbv_coe_lt_one_iff Q hc x).symm

/-- **Ostrowski's Theorem, non-archimedean case** A nontrivial non-archimedean absolute value on a
number field is equivalent to a `v`-adic absolute value attached to a unique
`v : HeightOneSpectrum (𝓞 K)`. -/
theorem exists_heightOneSpectrum_equiv_adicAbv :
    ∃! P : HeightOneSpectrum (𝓞 K), f ≈ adicAbv K P := by
  obtain ⟨P, ⟨_, hb, rfl⟩, -⟩ := exists_heightOneSpectrum_eq_adicAbv hfna hf_nontriv
  refine ⟨P, AbsoluteValue.isEquiv_iff_lt_one_iff.mpr fun _ ↦ ?_, fun Q hQ ↦ ?_⟩
  · exact (adicAbv_lt_one_iff P hb _).trans (adicAbv_lt_one_iff P _ _).symm
  · ext x
    exact (adicAbv_coe_lt_one_iff Q _ x).symm.trans <|
      hQ.lt_one_iff.symm.trans (adicAbv_coe_lt_one_iff P hb x)

/-- **Ostrowski's Theorem, non-archimedean case** A nontrivial non-archimedean absolute value on a
number field is equivalent to a unique finite place. -/
theorem existsUnique_finitePlace_isEquiv : ∃! w : FinitePlace K, f ≈ w.val := by
  refine FinitePlace.equivHeightOneSpectrum.symm.existsUnique_congr_right.mp ?_
  convert exists_heightOneSpectrum_equiv_adicAbv hfna hf_nontriv using 4
  exact AbsoluteValue.ext (FinitePlace.norm_embedding _)

@[deprecated (since := "2026-12-02")]
alias exists_finitePlace_equiv := existsUnique_finitePlace_isEquiv

end NumberField

end Non_archimedean

/-!
### The archimedean case

Every archimedean absolute value on `K` is equivalent to the absolute value associated to a complex
embedding. -/

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

section Archimedean

open Polynomial in
/-- For an absolute value `v` whose restriction to `ℚ` is equivalent to the usual absolute value,
`v x` is uniformly bounded when the images of `x` under all complex embeddings lie in the closed
unit disk. -/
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
    simp [p, IsRoot, eval_map, ← aeval_def, -WithAbs.algEquiv_symm_apply,
      ← WithAbs.algEquiv_symm_apply (R := ℚ), aeval_algHom_apply]
  -- The polynomial is monic, so Cauchy's root bound is at most `v C + 1`.
  have hb := hm.cauchyBound_le (B := ⟨_, v.nonneg C⟩) fun i _ ↦ hc i
  exact mod_cast ((hr.norm_lt_cauchyBound hm.ne_zero).trans_le hb).le

/-- Every archimedean absolute value on a number field is equivalent to the absolute value
associated to a complex embedding. -/
theorem exists_infinitePlace_isEquiv {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) :
    ∃ w : InfinitePlace K, v ≈ w.val := by
  have hQ := Rat.AbsoluteValue.under_isEquiv_real_of_not_isNonarchimedean hv
  have hv' := AbsoluteValue.IsNontrivial.of_not_isNonarchimedean hv
  by_contra! h
  -- The family consisting of `v` (at `none`) and all infinite places.
  let u (o : Option (InfinitePlace K)) : AbsoluteValue K ℝ := o.elim v (·.val)
  have hu (o : Option (InfinitePlace K)) : (u o).IsNontrivial := o.rec hv' (·.isNontrivial)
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
theorem existsUnique_infinitePlace_isEquiv {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) :
    ∃! w : InfinitePlace K, v ≈ w.val := by
  obtain ⟨w, hw⟩ := exists_infinitePlace_isEquiv hv
  -- Two candidates are equivalent through `v`; equivalent infinite places are equal.
  exact ⟨w, hw, fun w' hw' ↦ InfinitePlace.eq_iff_isEquiv.mpr (hw'.symm.trans hw)⟩

/-- **Ostrowski's Theorem, archimedean case**: every archimedean absolute value `v` on a number
field `K` is of the form `v x = ‖σ x‖ ^ t` for some embedding `σ : K →+* ℂ` and some
`t ∈ (0, 1]`. -/
theorem exists_complexEmbedding_rpow_eq {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) :
    ∃ σ : K →+* ℂ, ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x : K, v x = ‖σ x‖ ^ t := by
  obtain ⟨w, hw⟩ := exists_infinitePlace_isEquiv hv
  obtain ⟨t, ht, h⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hw.symm
  have h (x : K) : v x = ‖w.embedding x‖ ^ t := by
    grind [InfinitePlace.norm_embedding_eq, InfinitePlace.coe_apply]
  refine ⟨w.embedding, t, ⟨ht, ?_⟩, h⟩
  -- The triangle inequality gives `2 ^ t = v 2 ≤ 2`, hence `t ≤ 1`.
  rw [← Real.rpow_le_rpow_left_iff one_lt_two]
  simpa [h, map_ofNat w.embedding 2] using v.apply_nat_le_self 2

end Archimedean

/-!
### The main result
-/

/-- **Ostrowski's Theorem**: every nontrivial absolute value on a number field `K` is equivalent to
the absolute value of a unique infinite place of `K` or to the absolute value of a unique finite
place of `K`. -/
theorem existsUnique_infinitePlace_or_finitePlace_isEquiv {v : AbsoluteValue K ℝ}
    (hv : v.IsNontrivial) :
    (∃! w : InfinitePlace K, v ≈ w.val) ∨ ∃! w : FinitePlace K, v ≈ w.val := by
  by_cases hna : IsNonarchimedean v
  · exact .inr <| existsUnique_finitePlace_isEquiv hna hv
  · exact .inl <| existsUnique_infinitePlace_isEquiv hna

end NumberField
