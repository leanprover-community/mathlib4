/-
Copyright (c) 2025 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Padics.MahlerBasis

import Mathlib.Topology.Algebra.Monoid.AddChar

set_option doc.verso.suggestions false

/-!
# Additive characters of `ℤ_[p]`

We show that for any complete, ultrametric normed `ℤ_[p]`-algebra `R`, there is a bijection between
continuous additive characters `ℤ_[p] → R` and topologically nilpotent elements of `R`, given by
sending `κ` to the element `κ 1 - 1`. This is used to define the Mahler transform for `p`-adic
measures.

Note that if the norm on `R` is not strictly multiplicative, then the condition that `κ 1 - 1` be
topologically nilpotent is strictly weaker than assuming `‖κ 1 - 1‖ < 1`, although they are
equivalent if `NormMulClass R` holds.

## Main definitions and theorems:

* `addCharOfValueAtOne`: given a topologically nilpotent `r : R`, construct a continuous
  additive character of `ℤ_[p]` mapping `1` to `1 + r`.
* `continuousAddCharEquiv`: for any complete, ultrametric normed `ℤ_[p]`-algebra `R`, the map
  `addCharOfValueAtOne` defines a bijection between continuous additive characters `ℤ_[p] → R`
  and topologically nilpotent elements of `R`.
* `continuousAddCharEquivOfNormMul`: if the norm on `R` is strictly multiplicative (not just
  sub-multiplicative), then `addCharOfValueAtOne` is a bijection between continuous additive
  characters `ℤ_[p] → R` and elements of `R` with `‖r‖ < 1`.

## TODO

* Show that the above equivalences are homeomorphisms, for appropriate choices of the topology.
-/

@[expose] public section

open Filter

open scoped fwdDiff Topology

variable {p : ℕ} [Fact p.Prime]

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R]

lemma AddChar.tendsto_eval_one_sub_pow {κ : AddChar ℤ_[p] R} (hκ : Continuous κ) :
    Tendsto (fun n ↦ (κ 1 - 1) ^ n) atTop (𝓝 0) := by
  refine (PadicInt.fwdDiff_tendsto_zero ⟨κ, hκ⟩).congr fun n ↦ ?_
  simpa only [AddChar.map_zero_eq_one, mul_one] using! fwdDiff_addChar_eq κ 0 1 n

namespace PadicInt
variable [CompleteSpace R]

/-- The unique continuous additive character of `ℤ_[p]` mapping `1` to `1 + r`. -/
noncomputable def addCharOfValueAtOne (r : R) (hr : Tendsto (r ^ ·) atTop (𝓝 0)) :
    AddChar ℤ_[p] R where
  toFun := mahlerSeries (r ^ ·)
  map_zero_eq_one' := by
    rw [← Nat.cast_zero, mahlerSeries_apply_nat hr le_rfl, zero_add, Finset.sum_range_one,
      Nat.choose_self, pow_zero, one_smul]
  map_add_eq_mul' a b := by
    let F : C(ℤ_[p], R) := mahlerSeries (r ^ ·)
    change F (a + b) = F a * F b
    -- It is fiddly to show directly that `F (a + b) = F a * F b` for general `a, b`,
    -- so we prove it for `a, b ∈ ℕ` directly, and then deduce it for all `a, b` by continuity.
    have hF (n : ℕ) : F n = (r + 1) ^ n := by
      rw [mahlerSeries_apply_nat hr le_rfl, (Commute.one_right _).add_pow]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]
    congrm $((denseRange_natCast.prodMap denseRange_natCast).equalizer
     ((map_continuous F).comp continuous_add)
     (continuous_mul.comp (map_continuous <| F.prodMap F)) (funext fun ⟨m, n⟩ ↦ ?_)) (a, b)
    simp [← Nat.cast_add, hF, ContinuousMap.prodMap_apply, pow_add]

@[deprecated (since := "2026-12-21")]
alias addChar_of_value_at_one := addCharOfValueAtOne

@[fun_prop]
lemma continuous_addCharOfValueAtOne {r : R} (hr : Tendsto (r ^ ·) atTop (𝓝 0)) :
    Continuous (addCharOfValueAtOne r hr : ℤ_[p] → R) :=
  map_continuous (mahlerSeries (r ^ ·))

@[deprecated (since := "2026-12-21")]
alias continuous_addChar_of_value_at_one := continuous_addCharOfValueAtOne

lemma coe_addCharOfValueAtOne {r : R} (hr : Tendsto (r ^ ·) atTop (𝓝 0)) :
    (addCharOfValueAtOne r hr : ℤ_[p] → R) = mahlerSeries (r ^ ·) :=
  rfl

@[deprecated (since := "2026-12-21")]
alias coe_addChar_of_value_at_one := coe_addCharOfValueAtOne

@[simp]
lemma addCharOfValueAtOne_def {r : R} (hr : Tendsto (r ^ ·) atTop (𝓝 0)) :
    addCharOfValueAtOne r hr (1 : ℤ_[p]) = 1 + r := by
  change mahlerSeries (r ^ ·) ↑(1 : ℕ) = _
  rw [mahlerSeries_apply_nat hr le_rfl, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.choose_zero_right, Nat.choose_self, one_smul, one_smul, pow_zero, pow_one]

@[deprecated (since := "2026-12-21")]
alias addChar_of_value_at_one_def := addCharOfValueAtOne_def

lemma eq_addCharOfValueAtOne {r : R} (hr : Tendsto (r ^ ·) atTop (𝓝 0))
    {κ : AddChar ℤ_[p] R} (hκ : Continuous κ) (hκ' : κ 1 = 1 + r) :
    κ = addCharOfValueAtOne r hr :=
  denseRange_natCast.addChar_eq_of_eval_one_eq hκ (by fun_prop) (by simp [hκ'])

@[deprecated (since := "2026-12-21")]
alias eq_addChar_of_value_at_one := eq_addCharOfValueAtOne

variable (p R) in
/-- Equivalence between continuous additive characters `ℤ_[p] → R`, and `r ∈ R` with `r ^ n → 0`. -/
noncomputable def continuousAddCharEquiv :
    {κ : AddChar ℤ_[p] R // Continuous κ} ≃ {r : R // Tendsto (r ^ ·) atTop (𝓝 0)} where
  toFun := fun ⟨κ, hκ⟩ ↦ ⟨κ 1 - 1, κ.tendsto_eval_one_sub_pow hκ⟩
  invFun := fun ⟨r, hr⟩ ↦ ⟨_, continuous_addCharOfValueAtOne hr⟩
  left_inv := fun ⟨κ, hκ⟩ ↦ by simpa using (eq_addCharOfValueAtOne _ hκ (by abel)).symm
  right_inv := fun ⟨r, hr⟩ ↦ by simp [addCharOfValueAtOne_def hr]

@[simp] lemma continuousAddCharEquiv_apply {κ : AddChar ℤ_[p] R} (hκ : Continuous κ) :
    continuousAddCharEquiv p R ⟨κ, hκ⟩ = κ 1 - 1 :=
  rfl

@[simp] lemma continuousAddCharEquiv_symm_apply {r : R} (hr : Tendsto (r ^ ·) atTop (𝓝 0)) :
    (continuousAddCharEquiv p R).symm ⟨r, hr⟩ =
    (addCharOfValueAtOne r hr : AddChar ℤ_[p] R) :=
  rfl

section NormMulClass
variable [NormMulClass R]

variable (p R) in
/-- Equivalence between continuous additive characters `ℤ_[p] → R`, and `r ∈ R` with `‖r‖ < 1`,
for rings with strictly multiplicative norm. -/
noncomputable def continuousAddCharEquivOfNormMul :
    {κ : AddChar ℤ_[p] R // Continuous κ} ≃ {r : R // ‖r‖ < 1} :=
  (continuousAddCharEquiv p R).trans <|
    .subtypeEquivProp (by simp only [tendsto_pow_atTop_nhds_zero_iff_norm_lt_one])

@[deprecated (since := "2026-12-21")]
alias continuousAddCharEquiv_of_norm_mul := continuousAddCharEquivOfNormMul

@[simp] lemma continuousAddCharEquivOfNormMul_apply {κ : AddChar ℤ_[p] R} (hκ : Continuous κ) :
    continuousAddCharEquivOfNormMul p R ⟨κ, hκ⟩ = κ 1 - 1 :=
  rfl

@[deprecated (since := "2026-12-21")]
alias continuousAddCharEquiv_of_norm_mul_apply := continuousAddCharEquivOfNormMul_apply

@[simp] lemma continuousAddCharEquivOfNormMul_symm_apply {r : R} (hr : ‖r‖ < 1) :
    (continuousAddCharEquivOfNormMul p R).symm ⟨r, hr⟩ = (addCharOfValueAtOne r
    (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr hr) : AddChar ℤ_[p] R) :=
  rfl

@[deprecated (since := "2026-12-21")]
alias continuousAddCharEquiv_of_norm_mul_symm_apply := continuousAddCharEquivOfNormMul_symm_apply

end NormMulClass

end PadicInt
