/-
Copyright (c) 2025 William Coram. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William Coram
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Gauss norm for multivariate power series

This file defines the Gauss norm for power series. Given a multivariate power series `f`, a
function `v : R → ℝ` and a tuple `c` of real numbers, the Gauss norm is defined as the supremum of
the set of all values of `v (coeff t f) * ∏ i : t.support, c i` for all `t : σ →₀ ℕ`.

## Main definitions and results

* `MvPowerSeries.gaussNorm` is the supremum of the set of all values of
  `v (coeff t f) * ∏ i : t.support, c i` for all `t : σ →₀ ℕ`, where `f` is a multivariate power
  series, `v : R → ℝ` is a function and `c` is a tuple of real numbers.

* `MvPowerSeries.gaussNorm_nonneg`: if `v` is a non-negative function, then the Gauss norm is
  non-negative.
* `MvPowerSeries.gaussNorm_eq_zero_iff`: if `v` is a non-negative function and `v x = 0 ↔ x = 0`
  for all `x : R` and `c` is positive, then the Gauss norm is zero if and only if the power series
  is zero.

* `MvPowerSeries.gaussNorm_add_le_max`: if `v` is a non-negative non-archimedean function and the
  set of values `v (coeff t f) * ∏ i : t.support, c i` is bounded above (similarly for `g`), then
  the Gauss norm has the non-archimedean property.

* `MvPowerSeries.AchievesGaussNorm`: a type `i` is said to achieve gauss norm if
  `v (coeff i f) * i.prod (c · ^ ·) = gaussNorm v c f`.
* `MvPowerSeries.gaussNorm_neg`: if `v` has the property that `∀ i, v i = v (-i)` then
  `gaussNorm v c (-f) = gaussNorm v c f `.

* `MvPowerSeries.gaussNorm_mul_le`: if `v` is a non-negative non-archimedean function that has the
  the properties `∀ a b, v (a * b) ≤ v a * v b` and `v 0 = 0`, then for two `f g` that
  `HasGaussNorm` we have `gaussNorm v c (f * g) ≤ gaussNorm v c f * gaussNorm v c g`.

* `MvPowerSeries.gaussNorm_le_mul`: if `v` is a non-archimedean function that has the properties
  `∀ a b, v (a * b) = v a * v b` and `∀ a, v a = v (-a)`, then for `f g` such that
  `HasGaussNorm v c (f * g)` and a technical condition `hdom`, then we have
  `gaussNorm v c f * gaussNorm v c g ≤ gaussNorm v c (f * g)`.

* `MvPowerSeries.exists_achievesGaussNorm_dominant` gives a sufficient condition for `hdom` to hold;
  and specifically is what we use in the case of multivariate restricted power series.
-/

@[expose] public section

namespace MvPowerSeries

variable {R σ : Type*} (v : R → ℝ) (c : σ → ℝ) (f : MvPowerSeries σ R)

section Semiring

variable [Semiring R]

/-- Given a multivariate power series `f` in, a function `v : R → ℝ` and a tuple `c` of real
  numbers, the Gauss norm is defined as the supremum of the set of all values of
  `v (coeff t f) * ∏ i : t.support, c i` for all `t : σ →₀ ℕ`. -/
noncomputable def gaussNorm : ℝ :=
   ⨆ t : σ →₀ ℕ, v (coeff t f) * t.prod (c · ^ ·)

/-- We say `f` HasGaussNorm if the values `v (coeff t f) * ∏ i : t.support, c i` is bounded above,
  that is `gaussNorm f` is finite. -/
abbrev HasGaussNorm := BddAbove (Set.range (fun (t : σ →₀ ℕ) ↦ (v (coeff t f) * t.prod (c · ^ ·))))

/-- Predicate for when the gaussNorm is achieved by an index. -/
abbrev AchievesGaussNorm (i : σ →₀ ℕ) : Prop :=
  v (coeff i f) * i.prod (c · ^ ·) = gaussNorm v c f

@[simp]
theorem gaussNorm_zero (vZero : v 0 = 0) : gaussNorm v c 0 = 0 := by simp [gaussNorm, vZero]

lemma le_gaussNorm (hbd : HasGaussNorm v c f) (t : σ →₀ ℕ) :
    v (coeff t f) * t.prod (c · ^ ·) ≤ gaussNorm v c f := by
  apply le_ciSup hbd

lemma gaussNorm_nonneg (vNonneg : ∀ a, v a ≥ 0) : 0 ≤ gaussNorm v c f := by
  rw [gaussNorm]
  by_cases h : HasGaussNorm v c f
  · trans v (constantCoeff f)
    · simp [vNonneg]
    · convert! (le_gaussNorm v c f h 0)
      simp
  · simp [h]

lemma gaussNorm_eq_zero_iff (vZero : v 0 = 0) (vNonneg : ∀ a, v a ≥ 0)
    (h_eq_zero : ∀ x : R, v x = 0 → x = 0) (hc : ∀ i, 0 < c i) (hbd : HasGaussNorm v c f) :
    gaussNorm v c f = 0 ↔ f = 0 := by
  refine ⟨?_, fun hf ↦ by simp [hf, vZero]⟩
  contrapose!
  intro hf
  apply ne_of_gt
  obtain ⟨n, hn⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero f).mp hf
  calc
  0 < v (f.coeff n) * ∏ i ∈ n.support, (c i) ^ (n i) := by
    apply mul_pos _ (by exact Finset.prod_pos fun i a ↦ (fun i ↦ pow_pos (hc i) (n i)) i)
    grind
  _ ≤ _ := le_gaussNorm v c f hbd n

lemma gaussNorm_add_le_max (f g : MvPowerSeries σ R) (hc : 0 ≤ c)
    (vNonneg : ∀ a, v a ≥ 0) (hv : IsNonarchimedean v)
    (hbfd : HasGaussNorm v c f) (hbgd : HasGaussNorm v c g) :
    gaussNorm v c (f + g) ≤ max (gaussNorm v c f) (gaussNorm v c g) := by
  have H (t : σ →₀ ℕ) : 0 ≤ ∏ i ∈ t.support, c i ^ t i :=
    Finset.prod_nonneg (fun i hi ↦ pow_nonneg (hc i) (t i))
  have Final (t : σ →₀ ℕ) : v ((coeff t) (f + g)) * ∏ i ∈ t.support, c ↑i ^ t ↑i ≤
      max (v ((coeff t) f) * ∏ i ∈ t.support, c ↑i ^ t ↑i)
      (v ((coeff t) g) * ∏ i ∈ t.support, c ↑i ^ t ↑i) := by
    specialize hv (coeff t f) (coeff t g)
    rcases max_choice (v ((coeff t) f)) (v ((coeff t) g)) with h | h
    · have : max (v ((coeff t) f) * ∏ i ∈ t.support, c ↑i ^ t ↑i)
          (v ((coeff t) g) * ∏ i ∈ t.support, c ↑i ^ t ↑i) =
          (v ((coeff t) f) * ∏ i ∈ t.support, c ↑i ^ t ↑i) := by
        simp only [sup_eq_left]
        exact mul_le_mul_of_nonneg (by aesop) (by aesop) (by aesop) (H t)
      simp_rw [this]
      exact mul_le_mul_of_nonneg (by aesop) (by aesop) (by aesop) (H t)
    · have : max (v ((coeff t) f) * ∏ i ∈ t.support, c ↑i ^ t ↑i)
          (v ((coeff t) g) * ∏ i ∈ t.support, c ↑i ^ t ↑i) =
          (v ((coeff t) g) * ∏ i ∈ t.support, c ↑i ^ t ↑i) := by
        simp only [sup_eq_right]
        exact mul_le_mul_of_nonneg (by aesop) (by aesop) (by aesop) (H t)
      simp_rw [this]
      exact mul_le_mul_of_nonneg (by aesop) (by aesop) (by aesop) (H t)
  refine Real.iSup_le ?_ ?_
  · refine fun t ↦ calc
    _ ≤ _ := Final t
    _ ≤ max (gaussNorm v c f) (gaussNorm v c g) := by
      simp only [le_sup_iff]
      rcases max_choice (v ((coeff t) f) * ∏ i ∈ t.support, c i ^ t i)
        (v ((coeff t) g) * ∏ i ∈ t.support, c i ^ t i) with h | h
      · left
        simpa [h] using! le_gaussNorm v c f hbfd t
      · right
        simpa [h] using! le_gaussNorm v c g hbgd t
  · simp only [le_sup_iff]
    left
    exact gaussNorm_nonneg v c f vNonneg

private lemma c_prod_nonneg (hc : 0 ≤ c) (t : σ →₀ ℕ) : 0 ≤ t.prod (c · ^ ·) :=
  Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hc i) (t i))

lemma gaussNorm_mul_le (f g : MvPowerSeries σ R) (hc : 0 ≤ c) (vNonneg : ∀ a, v a ≥ 0)
    (vMul : ∀ a b, v (a * b) ≤ v a * v b) (vna : IsNonarchimedean v)
    (vZero : v 0 = 0) (hbfd : HasGaussNorm v c f) (hbgd : HasGaussNorm v c g) :
    gaussNorm v c (f * g) ≤ gaussNorm v c f * gaussNorm v c g := by
  classical
  refine Real.iSup_le ?_ ?_
  · intro t
    obtain ⟨k, hk, hsum⟩ := vna.finset_image_add _ (Finset.antidiagonal t)
      (fun x ↦ vZero.le.trans (vNonneg x))
    have hk' : k.1 + k.2 = t := by
      simpa [Finset.mem_antidiagonal] using hk (Finset.nonempty_def.mpr ⟨(t, 0), by simp⟩)
    have hprod : t.prod (c · ^ ·) = k.1.prod (c · ^ ·) * k.2.prod (c · ^ ·) := by
      simp [← hk', Finsupp.prod_add_index' (h := (c · ^ ·)) (by grind) (by grind)]
    rw [hprod]
    refine (mul_le_mul hsum (by rfl) (mul_nonneg (c_prod_nonneg c hc k.1) (c_prod_nonneg c hc k.2))
      (vNonneg _)).trans ?_
    have : v ((coeff k.1) f * (coeff k.2) g) * (k.1.prod (c · ^ ·) * k.2.prod (c · ^ ·)) ≤
        (v (coeff k.1 f) * k.1.prod (c · ^ ·)) * (v (coeff k.2 g) * k.2.prod (c · ^ ·)) := by
      calc
      _ ≤ v (coeff k.1 f) * v (coeff k.2 g) * (k.1.prod (c · ^ ·) * k.2.prod (c · ^ ·)) :=
        mul_le_mul (vMul _ _) (by rfl) (mul_nonneg (c_prod_nonneg c hc k.1)
          (c_prod_nonneg c hc k.2)) (mul_nonneg (vNonneg _) (vNonneg _))
      _ = _ := by ring
    exact this.trans (mul_le_mul (le_gaussNorm v c f hbfd k.1) (le_gaussNorm v c g hbgd k.2)
      (mul_nonneg (vNonneg _) (c_prod_nonneg c hc k.2)) (gaussNorm_nonneg v c f vNonneg))
  · exact mul_nonneg (gaussNorm_nonneg v c f vNonneg) (gaussNorm_nonneg v c g vNonneg)

lemma hasGaussNorm_of_finite_support (vZero : v 0 = 0) (f : MvPowerSeries σ R)
    (hf : (Function.support fun t ↦ coeff t f).Finite) : HasGaussNorm v c f := by
  refine ((hf.image fun t ↦ v (coeff t f) * t.prod (c · ^ ·)).union
    (Set.finite_singleton 0)).bddAbove.mono ?_
  rintro x ⟨t, rfl⟩
  by_cases ht : coeff t f = 0
  · exact Or.inr (by simp [ht, vZero])
  · exact Or.inl ⟨t, Function.mem_support.mpr ht, rfl⟩

lemma hasGaussNorm_monomial (vZero : v 0 = 0) (t : σ →₀ ℕ) (r : R) :
    HasGaussNorm v c (monomial t r) :=
  hasGaussNorm_of_finite_support v c vZero _ <| (Set.finite_singleton t).subset fun s hs ↦ by
    by_contra h
    exact Function.mem_support.mp hs (coeff_monomial_ne h r)

lemma gaussNorm_monomial_of_nonneg (vZero : v 0 = 0) (vNonneg : ∀ a, v a ≥ 0) (t : σ →₀ ℕ)
    (r : R) (hprod : 0 ≤ t.prod (c · ^ ·)) :
    gaussNorm v c (monomial t r) = v r * t.prod (c · ^ ·) := by
  refine le_antisymm (ciSup_le fun s ↦ ?_) ?_
  · rcases eq_or_ne s t with rfl | hs
    · rw [coeff_monomial_same]
    · rw [coeff_monomial_ne hs, vZero, zero_mul]
      exact mul_nonneg (vNonneg r) hprod
  · simpa [coeff_monomial_same] using
      le_gaussNorm v c (monomial t r) (hasGaussNorm_monomial v c vZero t r) t

lemma gaussNorm_monomial (vZero : v 0 = 0) (vNonneg : ∀ a, v a ≥ 0) (hc : 0 ≤ c) (t : σ →₀ ℕ)
    (r : R) : gaussNorm v c (monomial t r) = v r * t.prod (c · ^ ·) :=
  gaussNorm_monomial_of_nonneg v c vZero vNonneg t r <|
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i) (t i)

lemma gaussNorm_C (vZero : v 0 = 0) (vNonneg : ∀ a, v a ≥ 0) (r : R) :
    gaussNorm v c (C r) = v r := by
  simpa using gaussNorm_monomial_of_nonneg v c vZero vNonneg 0 r (by simp)

lemma gaussNorm_one (vZero : v 0 = 0) (vNonneg : ∀ a, v a ≥ 0) :
    gaussNorm v c 1 = v 1 := by
  simpa using gaussNorm_C v c vZero vNonneg 1

lemma gaussNorm_X (vZero : v 0 = 0) (vNonneg : ∀ a, v a ≥ 0) (s : σ) (hc : 0 ≤ c s) :
    gaussNorm v c (X s) = v 1 * c s := by
  simpa [X_def] using gaussNorm_monomial_of_nonneg v c vZero vNonneg (Finsupp.single s 1) 1
    (by aesop)

lemma gaussNorm_of_c_eq_zero (vNonneg : ∀ a, v a ≥ 0) (f : MvPowerSeries σ R) :
    gaussNorm v 0 f = v (constantCoeff f) := by
  classical
  have hprod (t : σ →₀ ℕ) : t.prod ((0 : σ → ℝ) · ^ ·) = if t = 0 then 1 else 0 := by
    split_ifs with h
    · simp [h]
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h
      have hi' : t i ≠ 0 := by simpa using hi
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi') (by simp [zero_pow hi'])
  have hbdd : HasGaussNorm v (0 : σ → ℝ) f := by
    refine ((Set.finite_singleton (v (constantCoeff f))).union
      (Set.finite_singleton 0)).bddAbove.mono ?_
    rintro x ⟨t, rfl⟩
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · aesop
  refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
  · rw [hprod]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · simpa [ite_eq_right ht, mul_zero] using vNonneg _
  · simpa using le_gaussNorm v 0 f hbdd 0

lemma gaussNorm_map {S : Type*} [Semiring S] (w : S → ℝ) (φ : R →+* S)
    (hφ : ∀ a, w (φ a) = v a) (f : MvPowerSeries σ R) :
    gaussNorm w c (map φ f) = gaussNorm v c f := by
  simp only [gaussNorm, coeff_map, hφ]

end Semiring

variable [Ring R]

lemma gaussNorm_neg (vNeg : ∀ x, v (-x) = v x) (f : MvPowerSeries σ R) :
    gaussNorm v c (-f) = gaussNorm v c f  := by
  simp_rw [gaussNorm]
  have (t : σ →₀ ℕ) : (coeff t) (-f) = - (coeff t) f := by rfl
  simp_rw [this, vNeg]

section absoluteValue

variable {α S : Type*} [LinearOrder S] [AddCommGroup α] (f : α → S)

lemma ultrametric_strict (na : IsNonarchimedean f)
    (Neg : ∀ a, f a = f (-a)) {a b : α} (hne : f a ≠ f b) : f (a + b) = max (f a) (f b) := by
  wlog hab : f a > f b generalizing a b replacing hne with H
  · simpa [add_comm, max_comm] using (H ((not_lt.mp hab).lt_of_ne hne))
  apply le_antisymm (na a b)
  rcases le_max_iff.mp (na (a + b) (-b)) with h | h
  · simpa [max_eq_left (le_of_lt hab)] using h
  · exact absurd h (not_le.mpr (by simpa [Neg b] using hab))

variable [Semiring S]

lemma Finset.Nonempty.map_sum_le_sup'_map
    {α S : Type*} [LinearOrder S] [AddCommMonoid α] (g : α → S)
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → α)
    (na : ∀ a b, g (a + b) ≤ max (g a) (g b)) :
    g (∑ i ∈ s, f i) ≤ s.sup' hs fun x ↦ g (f x) := by
  simp only [Finset.le_sup'_iff]
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simp only [Finset.mem_singleton, Finset.sum_singleton, exists_eq_left, le_refl]
  | cons j s hj _ IH =>
      simp only [Finset.sum_cons, Finset.mem_cons, exists_eq_or_imp]
      refine (le_total (g (∑ i ∈ s, f i)) (g (f j))).imp ?_ ?_ <;> intro h
      · exact (na _ _).trans (max_eq_left h).le
      · exact ⟨_, IH.choose_spec.left, (na _ _).trans
          ((max_eq_right h).le.trans IH.choose_spec.right)⟩

variable [DecidableEq σ] (f g : MvPowerSeries σ R)

lemma antidiagonal_dominant (i j : σ →₀ ℕ) (vna : IsNonarchimedean v)
    (vMulEq : ∀ a b, v (a * b) = v a * v b) (vNeg : ∀ a, v a = v (-a))
    (hdom : ∀ p ∈ Finset.antidiagonal (i + j), p ≠ (i, j) →
      v (coeff p.1 f * coeff p.2 g) < v (coeff i f) * v (coeff j g)) :
    v (coeff (i + j) (f * g))  = v (coeff i f * coeff j g) := by
  rw [← vMulEq] at hdom
  rw [coeff_mul, vna.apply_sum_eq_of_lt _ (by grind) (s := Finset.antidiagonal (i + j))
    (Finset.mem_antidiagonal.mpr rfl) hdom]

lemma gaussNorm_le_mul (vMulEq : ∀ a b, v (a * b) = v a * v b)
    (vna : IsNonarchimedean v) (vNeg : ∀ a, v a = v (-a))
    (hbfg : HasGaussNorm v c (f * g))
    (hdom : ∃ i j, AchievesGaussNorm v c f i ∧ AchievesGaussNorm v c g j ∧
      ∀ p ∈ Finset.antidiagonal (i + j), p ≠ (i, j) →
        v (coeff p.1 f * coeff p.2 g) < v (coeff i f) * v (coeff j g)) :
    gaussNorm v c f * gaussNorm v c g ≤ gaussNorm v c (f * g) := by
  obtain ⟨i₀, j₀, hi₀, hj₀, hdom'⟩ := hdom
  unfold AchievesGaussNorm at hi₀ hj₀
  calc
    _  = (v (coeff i₀ f) * i₀.prod (c · ^ ·)) * (v (coeff j₀ g) * j₀.prod (c · ^ ·)) := by
          rw [← hi₀, ← hj₀]
    _ = v (coeff i₀ f) * v (coeff j₀ g) * ((i₀ + j₀).prod (c · ^ ·)) := by
          have hprod : (i₀ + j₀).prod (c · ^ ·) = i₀.prod (c · ^ ·) * j₀.prod (c · ^ ·) := by
            simp [Finsupp.prod_add_index', pow_add]
          rw [hprod]; ring
    _ = v (coeff i₀ f * coeff j₀ g) * (i₀ + j₀).prod (c · ^ ·) := by rw [vMulEq]
    _ = v (coeff (i₀ + j₀) (f * g)) * (i₀ + j₀).prod (c · ^ ·) := by
      rw [antidiagonal_dominant v f g i₀ j₀ vna vMulEq vNeg hdom']
    _ ≤ gaussNorm v c (f * g) := le_gaussNorm v c (f * g) hbfg (i₀ + j₀)

lemma gaussNorm_mul_eq_mul (f g : MvPowerSeries σ R) (hf : HasGaussNorm v c f)
    (hg : HasGaussNorm v c g) (hfg : HasGaussNorm v c (f * g))
    (vNonneg : ∀ a, v a ≥ 0) (vZero : v 0 = 0) (vNA : IsNonarchimedean v)
    (vMulEq : ∀ (a b : R), v (a * b) = v a * v b) (vNeg : ∀ (a : R), v (-a) = v a)
    (h_eq_zero : ∀ (x : R), v x = 0 → x = 0) (hc : ∀ (i : σ), 0 < c i)
    (hdom : ∃ i j, AchievesGaussNorm v c f i ∧ AchievesGaussNorm v c g j ∧
      ∀ p ∈ Finset.antidiagonal (i + j), p ≠ (i, j) → v (coeff p.1 f * coeff p.2 g) <
      v (coeff i f) * v (coeff j g)) :
    gaussNorm v c (f * g) = gaussNorm v c f * gaussNorm v c g := by
  by_cases hf' : f = 0
  · simp [hf', gaussNorm_zero v c vZero]
  by_cases hg' : g = 0
  · simp [hg', gaussNorm_zero v c vZero]
  have hf1 : gaussNorm v c f ≠ 0 := by
    convert gaussNorm_eq_zero_iff v c f vZero vNonneg h_eq_zero hc hf
    grind
  have hg1 : gaussNorm v c g ≠ 0 := by
    convert gaussNorm_eq_zero_iff v c g vZero vNonneg h_eq_zero hc hg
    grind
  apply ge_antisymm_iff.mpr
  constructor
  · exact gaussNorm_le_mul v c f g vMulEq vNA (by grind) hfg hdom
  · exact gaussNorm_mul_le v c f g (StrongLT.le hc) vNonneg (by grind) vNA vZero hf hg

variable {f g} in
lemma exists_achievesGaussNorm_dominant (vNonneg : ∀ a, v a ≥ 0)
    (vMul : ∀ a b, v (a * b) ≤ v a * v b) (hc : 0 ≤ c)
    (hbf : HasGaussNorm v c f) (hbg : HasGaussNorm v c g)
    (hf_fin : {a | AchievesGaussNorm v c f a}.Finite)
    (hg_fin : {a | AchievesGaussNorm v c g a}.Finite)
    (hf_ex : ∃ a, AchievesGaussNorm v c f a) (hg_ex : ∃ a, AchievesGaussNorm v c g a)
    (hf0 : gaussNorm v c f ≠ 0) (hg0 : gaussNorm v c g ≠ 0) :
    ∃ i j, AchievesGaussNorm v c f i ∧ AchievesGaussNorm v c g j ∧
      (∀ p ∈ Finset.antidiagonal (i + j), p ≠ (i, j) →
        v (coeff p.1 f * coeff p.2 g) < v (coeff i f) * v (coeff j g)) := by
  obtain ⟨i, hi, j, hj, hij⟩ := UniqueSums.uniqueAdd_of_nonempty (hf_ex.imp fun _ ha ↦
    hf_fin.mem_toFinset.mpr ha) (hg_ex.imp fun _ ha ↦ hg_fin.mem_toFinset.mpr ha)
  rw [Set.Finite.mem_toFinset] at hi hj
  refine ⟨i, j, hi, hj, fun p hp hpne ↦ ?_⟩
  -- the unique-sum pair strictly dominates every other pair on the antidiagonal
  have hmul_strict :
      (v (coeff p.1 f) * p.1.prod (c · ^ ·)) * (v (coeff p.2 g) * p.2.prod (c · ^ ·)) <
      (v (coeff i f) * i.prod (c · ^ ·)) * (v (coeff j g) * j.prod (c · ^ ·)) := by
    rcases ((le_gaussNorm v c f hbf p.1).trans_eq hi.symm).lt_or_eq with h1 | h1eq
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1
        ((le_gaussNorm v c g hbg p.2).trans_eq hj.symm)
        (mul_nonneg (vNonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i) (p.1 i)))
        (((gaussNorm_nonneg v c g vNonneg).lt_of_ne' hg0).trans_eq hj.symm)
    rcases ((le_gaussNorm v c g hbg p.2).trans_eq hj.symm).lt_or_eq with h2 | h2eq
    · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        ((le_gaussNorm v c f hbf p.1).trans_eq hi.symm) h2 (mul_nonneg (vNonneg _)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i) (p.2 i)))
        (((gaussNorm_nonneg v c f vNonneg).lt_of_ne' hf0).trans_eq hi.symm)
    obtain ⟨h1, h2⟩ := hij (hf_fin.mem_toFinset.mpr (h1eq.trans hi))
      (hg_fin.mem_toFinset.mpr (h2eq.trans hj)) (Finset.mem_antidiagonal.1 hp)
    exact absurd (Prod.ext h1 h2) hpne
  have hprod : p.1.prod (c · ^ ·) * p.2.prod (c · ^ ·) = i.prod (c · ^ ·) * j.prod (c · ^ ·) := by
    simp only [← Finsupp.prod_add_index' (h := (c · ^ ·)) (fun _ ↦ pow_zero _)
      (fun _ _ _ ↦ pow_add _ _ _), Finset.mem_antidiagonal.1 hp]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (v (coeff i f)), hprod] at hmul_strict
  exact (vMul _ _).trans_lt (lt_of_mul_lt_mul_right hmul_strict
    (mul_nonneg (Finset.prod_nonneg fun a _ ↦ pow_nonneg (hc a) (i a))
    (Finset.prod_nonneg fun a _ ↦ pow_nonneg (hc a) (j a))))

end absoluteValue

end MvPowerSeries
