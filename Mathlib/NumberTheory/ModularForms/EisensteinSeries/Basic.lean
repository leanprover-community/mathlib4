/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.MDifferentiable

/-!
# Eisenstein series are Modular Forms

We show that Eisenstein series of weight `k` and level `Γ(N)` with congruence condition
`a : Fin 2 → ZMod N` are Modular Forms.

## TODO

Add q-expansions and prove that they are not all identically zero.
-/

@[expose] public section

noncomputable section

namespace ModularForm

open EisensteinSeries CongruenceSubgroup

open scoped MatrixGroups

/-- This defines Eisenstein series as modular forms of weight `k`, level `Γ(N)` and congruence
condition given by `a : Fin 2 → ZMod N`. -/
def eisensteinSeriesMF {k : ℤ} {N : ℕ} [NeZero N] (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    ModularForm Γ(N) k where
  toFun := eisensteinSeriesSIF a k
  slash_action_eq' := (eisensteinSeriesSIF a k).slash_action_eq'
  holo' := eisensteinSeriesSIF_mdifferentiable hk a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ hγ ↦ isBoundedAtImInfty_eisensteinSeriesSIF a hk γ

/-- Normalised Eisenstein series of level 1 and weight `k`,
here they have been scaled by `1/2` since we sum over coprime pairs. -/
def E {k : ℕ} (hk : 3 ≤ k) : ModularForm 𝒮ℒ k :=
  ((1 / 2 : ℂ) • eisensteinSeriesMF (mod_cast hk) 0).copy _ rfl Gamma_one_coe_eq_SL.symm

/-- The normalised level 1 Eisenstein series of weight 4. -/
abbrev E₄ : ModularForm 𝒮ℒ 4 := E (by simp : 3 ≤ 4)

/-- The normalised level 1 Eisenstein series of weight 6. -/
abbrev E₆ : ModularForm 𝒮ℒ 6 := E (by simp : 3 ≤ 6)

end ModularForm

section G_eq_sum_E

open UpperHalfPlane EisensteinSeries

variable {N : ℕ} {r : ℕ} (a : Fin 2 → ZMod N)

lemma tsum_zpow_eq_LFunction [NeZero N] (n : (ZMod N)ˣ) {k : ℤ} (hk : 1 < k) :
    ∑' m : ℕ, {m : ℕ | (m : ZMod N) = n}.indicator (fun m ↦ (m : ℂ) ^ (-k)) m =
      ZMod.LFunction (Pi.single n.val 1) k := by
  rw [ZMod.LFunction_eq_LSeries _ (mod_cast hk)]
  refine tsum_congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Set.indicator_apply, show k ≠ 0 by omega]
  · simp [Set.indicator_apply, Pi.single_apply, hm, div_eq_mul_inv]

lemma tsum_gammaSet_eisSummand_of_coprime {k : ℤ} (hk : k ≠ 0) (z : ℍ) (h : r.Coprime N) :
    ∑' v : gammaSet N r a, eisSummand k v z =
      (r : ℂ) ^ (-k) * eisensteinSeries ((ZMod.unitOfCoprime r h)⁻¹ • a) k z := by
  rcases eq_or_ne r 0 with rfl | hr
  · obtain rfl : N = 1 := N.coprime_zero_left.mp h
    have h0 : gammaSet 1 0 a = {0} := by
      ext
      simp [gammaSet_one_eq, Int.gcd_eq_zero_iff, funext_iff]
    rw [h0, tsum_singleton 0 (eisSummand k · z)]
    simp [eisSummand, zero_zpow _ (neg_ne_zero.mpr hk)]
  · have : NeZero r := ⟨hr⟩
    rw [eisensteinSeries, ← (bijOn_divIntMap_gammaSet a h).equiv _ |>.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    conv_lhs => rw [gammaSet_eq_gcd_mul_divIntMap ((gammaSet_one_mem_iff r _).mpr v.property.2),
      ← natCast_zsmul, eisSummand_smul]
    norm_cast

theorem G_eq_sum_E [NeZero N] {k : ℤ} (hk : 3 ≤ k) (z : ℍ) :
    eisensteinSeriesG a k z = ∑ n : (ZMod N)ˣ,
      ZMod.LFunction (Pi.single n.val 1) k * eisensteinSeries (n⁻¹ • a) k z := by
  have hk0 : k ≠ 0 := by omega
  have hσ : Summable fun p : Σ r : {r : ℕ // r.Coprime N}, gammaSet N r a ↦ eisSummand k p.2 z :=
    (gammaSetCoprimeSigmaEquiv a).summable_iff.mp
      ((summable_norm_eisSummand hk z).of_norm.subtype _)
  have h1 : eisensteinSeriesG a k z =
      ∑' p : Σ r : {r : ℕ // r.Coprime N}, gammaSet N r a, eisSummand k p.2 z :=
    ((gammaSetCoprimeSigmaEquiv a).symm.tsum_eq (eisSummand k · z)).symm
  let φ (r : {r : ℕ // r.Coprime N}) : (ZMod N)ˣ := ZMod.unitOfCoprime r r.property
  rw [h1, hσ.tsum_sigma, ← (hσ.sigma.hasSum.tsum_fiberwise φ).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h3 (p : φ ⁻¹' {n}) : ∑' v : gammaSet N p.val a, eisSummand k v z =
      p.val ^ (-k) * eisensteinSeries (n⁻¹ • a) k z := by
    rw [tsum_gammaSet_eisSummand_of_coprime a hk0 z p.val.property]
    congr
    exact p.property
  rw [tsum_congr h3, tsum_mul_right, ← tsum_zpow_eq_LFunction n (by omega), ← tsum_subtype]
  congr 1
  let e : φ ⁻¹' {n} ≃ {m : ℕ | (m : ZMod N) = n} :=
    { toFun x := ⟨x.val, (ZMod.coe_unitOfCoprime _ _).symm.trans congr($(x.property).val)⟩
      invFun m := ⟨⟨m, (ZMod.isUnit_iff_coprime m N).mp (by simp [m.property.out])⟩,
        Units.ext <| (ZMod.coe_unitOfCoprime _ _).trans m.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact e.tsum_eq fun m ↦ (m.val : ℂ) ^ (-k)

end G_eq_sum_E

namespace ModularForm

open UpperHalfPlane EisensteinSeries CongruenceSubgroup

/-- The Eisenstein series `G` of weight `k`, level `Γ(N)` and congruence condition
`a : Fin 2 → ZMod N` as a modular form. -/
def eisensteinSeriesGMF {k : ℤ} {N : ℕ} [NeZero N] (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    ModularForm Γ(N) k :=
  ∑ n : (ZMod N)ˣ, ZMod.LFunction (Pi.single n.val 1) k • eisensteinSeriesMF hk (n⁻¹ • a)

lemma eisensteinSeriesGMF_apply {k : ℤ} {N : ℕ} [NeZero N] (hk : 3 ≤ k) (a : Fin 2 → ZMod N)
    (z : ℍ) : eisensteinSeriesGMF hk a z = eisensteinSeriesG a k z := by
  simp [eisensteinSeriesGMF, G_eq_sum_E a hk z]
  rfl

end ModularForm
