/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Linear maps acting on families of multivariate power series

A family `v : ι → MvPowerSeries σ R` in which every monomial occurs in only finitely many `v i`
is identified with `ofFamily v : MvPowerSeries σ (ι →₀ R)`, on which a linear map
`L : (ι →₀ R) →ₗ[R] (τ →₀ R)` acts by `lmap L`.
-/

@[expose] public section

noncomputable section

namespace MvPowerSeries

open Function

variable {ι τ σ υ R : Type*}

section Semiring

variable [Semiring R] (L : (ι →₀ R) →ₗ[R] (τ →₀ R)) {v : ι → MvPowerSeries σ R}

/-- The family of components of a power series with coefficients in `ι →₀ R`, as a linear map. -/
def toFamily : MvPowerSeries σ (ι →₀ R) →ₗ[R] ι → MvPowerSeries σ R where
  toFun F i := fun d ↦ F d i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coeff_toFamily (F : MvPowerSeries σ (ι →₀ R)) (i : ι) (d : σ →₀ ℕ) :
    coeff d (F.toFamily i) = F d i := rfl

@[simp]
theorem constantCoeff_toFamily (F : MvPowerSeries σ (ι →₀ R)) (i : ι) :
    constantCoeff (F.toFamily i) = F 0 i := rfl

theorem finite_coeff_toFamily (F : MvPowerSeries σ (ι →₀ R)) (d : σ →₀ ℕ) :
    {i | coeff d (F.toFamily i) ≠ 0}.Finite :=
  (F d).hasFiniteSupport

open Classical in
/-- A family of power series as a power series with coefficients in `ι →₀ R` (junk value `0`
where the coefficients are not finitely supported). -/
def ofFamily (v : ι → MvPowerSeries σ R) : MvPowerSeries σ (ι →₀ R) :=
  fun d ↦ if h : {i | coeff d (v i) ≠ 0}.Finite then Finsupp.ofSupportFinite
    (fun i ↦ coeff d (v i)) h else 0

theorem ofFamily_apply (hv : ∀ d, {i | coeff d (v i) ≠ 0}.Finite) (d : σ →₀ ℕ) (i : ι) :
    ofFamily v d i = coeff d (v i) := by
  simp only [ofFamily, dite_eq_left (hv d)]
  rfl

@[simp]
theorem ofFamily_toFamily (F : MvPowerSeries σ (ι →₀ R)) : ofFamily F.toFamily = F :=
  funext fun d ↦ Finsupp.ext fun i ↦ by simp [ofFamily_apply (finite_coeff_toFamily F)]

theorem toFamily_ofFamily (hv : ∀ d, {i | coeff d (v i) ≠ 0}.Finite) :
    (ofFamily v).toFamily = v := by
  funext i
  ext d
  simp [ofFamily_apply hv]

theorem ofFamily_apply_eq_zero {d : σ →₀ ℕ} (h : ∀ i, coeff d (v i) = 0) : ofFamily v d = 0 := by
  ext i
  simp [ofFamily, h, Finsupp.ofSupportFinite_coe]

@[simp]
theorem ofFamily_zero : ofFamily (0 : ι → MvPowerSeries σ R) = 0 :=
  funext fun _ ↦ ofFamily_apply_eq_zero fun _ ↦ by simp

variable (ι σ R) in
/-- For a finite index type `ι`, families of power series indexed by `ι` are linearly equivalent to
power series with coefficients in `ι →₀ R`. -/
@[simps -fullyApplied]
def ofFamilyLinearEquiv [Finite ι] :
    (ι → MvPowerSeries σ R) ≃ₗ[R] MvPowerSeries σ (ι →₀ R) where
  __ := toFamily.inverse ofFamily ofFamily_toFamily
    fun _ ↦ toFamily_ofFamily fun _ ↦ Set.toFinite _
  toFun := ofFamily
  invFun := toFamily
  left_inv _ := toFamily_ofFamily fun _ ↦ Set.toFinite _
  right_inv := ofFamily_toFamily

theorem constantCoeff_toFamily_lmap_ofFamily (hv0 : ∀ i, constantCoeff (v i) = 0) (j : τ) :
    constantCoeff ((lmap L (ofFamily v)).toFamily j) = 0 := by
  simp [lmap_apply, ofFamily_apply_eq_zero (d := 0) (by simpa using hv0)]

variable {L} in
theorem eq_zero_of_lmap_ofFamily_eq_zero (hv : ∀ d, {i | coeff d (v i) ≠ 0}.Finite)
    (hL : Injective L) (h : lmap L (ofFamily v) = 0) : v = 0 := by
  ext i d
  have hd : L (ofFamily v d) = 0 := congrFun h d
  simpa [ofFamily_apply hv] using congr($((map_eq_zero_iff L hL).mp hd) i)

end Semiring

section CommRing

variable [CommRing R] (L : (ι →₀ R) →ₗ[R] (τ →₀ R)) {v : ι → MvPowerSeries σ R}

theorem HasSubst.toFamily {F : MvPowerSeries σ (ι →₀ R)} (hF : ∀ i, IsNilpotent (F 0 i)) :
    HasSubst F.toFamily where
  const_coeff := hF
  coeff_zero := finite_coeff_toFamily F

theorem HasSubst.toFamily_lmap_ofFamily (hv0 : ∀ i, constantCoeff (v i) = 0) :
    HasSubst (lmap L (ofFamily v)).toFamily :=
  .toFamily fun j ↦ by simp [lmap_apply, ofFamily_apply_eq_zero (d := 0) (by simpa using hv0)]

theorem subst_toFamily_lmap_ofFamily (hv : HasSubst v) {a : σ → MvPowerSeries υ R}
    (ha : HasSubst a) (j : τ) :
    ((lmap L (ofFamily v)).toFamily j).subst a =
      (lmap L (ofFamily fun i ↦ (v i).subst a)).toFamily j := by
  classical
  ext e
  let c : (σ →₀ ℕ) → R := fun d ↦ coeff e (d.prod fun s n ↦ a s ^ n)
  have h1 (d : σ →₀ ℕ) : coeff d (fun _ ↦ (1 : R) : MvPowerSeries σ R) = 1 := rfl
  have hD : (Function.support c).Finite :=
    (coeff_subst_finite ha (fun _ ↦ 1 : MvPowerSeries σ R) e).subset fun d hd ↦ by
      simpa [Function.mem_support, h1, c] using hd
  have hsub (f : MvPowerSeries σ R) :
      coeff e (f.subst a) = ∑ d ∈ hD.toFinset, c d * coeff d f := by
    rw [coeff_subst ha]
    exact (finsum_eq_sum_of_support_subset _ <| Function.support_subset_iff'.mpr <| by
      simp +contextual [c]).trans (Finset.sum_congr rfl fun d _ ↦ mul_comm _ _)
  have hW : ofFamily (fun i ↦ (v i).subst a) e = ∑ d ∈ hD.toFinset, c d • ofFamily v d := by
    ext i
    simp [ofFamily_apply hv.coeff_zero, ofFamily_apply (hv.subst ha).coeff_zero, hsub]
  rw [coeff_toFamily, lmap_apply, hW, hsub]
  simp [lmap_apply]

end CommRing

end MvPowerSeries
