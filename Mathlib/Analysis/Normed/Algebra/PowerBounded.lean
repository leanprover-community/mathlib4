/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Power bounded elements

An element `a` of a seminormed ring is *power bounded* if the norms `‖a ^ n‖` are bounded uniformly
in `n : ℕ`.

Results specific to continuous linear maps can be found in
`Mathlib/Analysis/Normed/Operator/PowerBounded.lean`.

## Main definitions

* `IsPowerBounded a`: the powers of `a` are uniformly bounded in norm.

## Main statements

* `IsPowerBounded.of_norm_le_one`: elements of norm at most one are power bounded.
* `IsPowerBounded.mul`: the product of two commuting power bounded elements is power bounded.
* `IsPowerBounded.map`: power boundedness is preserved by continuous algebra homomorphisms.
* `IsPowerBounded.gelfandRadius_le_one`: the Gelfand radius of a power bounded element is at most
  one.
* `IsPowerBounded.of_gelfandRadius_lt_one`: an element with Gelfand radius less than one is power
  bounded.
* `IsPowerBounded.spectralRadius_le_one`: the spectral radius of a power bounded element of a Banach
  algebra is at most one.
* `IsPowerBounded.of_spectralRadius_lt_one`: an element of a complex Banach algebra with spectral
  radius less than one is power bounded.
-/

@[expose] public section

variable {A : Type*}

section SeminormedRing

variable [SeminormedRing A] {a b : A}

/-- An element of a seminormed ring is power bounded if the norms of its powers are uniformly
bounded. -/
def IsPowerBounded (a : A) : Prop := ∃ C : ℝ, ∀ n : ℕ, ‖a ^ n‖ ≤ C

theorem isPowerBounded_iff_isBounded_range :
    IsPowerBounded a ↔ Bornology.IsBounded (Set.range (a ^ · : ℕ → A)) := by
  simp [IsPowerBounded, isBounded_iff_forall_norm_le]

namespace IsPowerBounded

theorem of_norm_le_one (ha : ‖a‖ ≤ 1) : IsPowerBounded a := by
  refine ⟨max ‖(1 : A)‖ 1, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact (norm_pow_le' a hn).trans <| (pow_le_one₀ (norm_nonneg a) ha).trans (le_max_right _ _)

@[simp]
protected theorem zero : IsPowerBounded (0 : A) :=
  of_norm_le_one (by simp)

@[simp]
protected theorem one : IsPowerBounded (1 : A) :=
  ⟨‖(1 : A)‖, by simp⟩

protected theorem pow (ha : IsPowerBounded a) (k : ℕ) : IsPowerBounded (a ^ k) := by
  obtain ⟨C, hC⟩ := ha
  exact ⟨C, fun n ↦ by simpa only [← pow_mul] using hC (k * n)⟩

protected theorem mul (ha : IsPowerBounded a) (hb : IsPowerBounded b) (hab : Commute a b) :
    IsPowerBounded (a * b) := by
  obtain ⟨C, hC⟩ := ha
  obtain ⟨D, hD⟩ := hb
  refine ⟨C * D, fun n ↦ ?_⟩
  rw [hab.mul_pow]
  exact norm_mul_le_of_le (hC n) (hD n)

protected theorem smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] {c : 𝕜}
    (ha : IsPowerBounded a) (hc : ‖c‖ ≤ 1) : IsPowerBounded (c • a) := by
  obtain ⟨C, hC⟩ := ha
  refine ⟨C, fun n ↦ ?_⟩
  rw [smul_pow, norm_smul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg c) hc)).trans (hC n)

/-- Power boundedness is preserved by bounded multiplicative maps, which need not be linear. See
`IsPowerBounded.map` for a version for continuous algebra homomorphisms. -/
theorem map_of_bound {B F : Type*} [SeminormedRing B] [FunLike F A B] [MonoidHomClass F A B]
    (ha : IsPowerBounded a) (f : F) {K : ℝ} (hK : 0 ≤ K) (hf : ∀ x, ‖f x‖ ≤ K * ‖x‖) :
    IsPowerBounded (f a) := by
  obtain ⟨C, hC⟩ := ha
  exact ⟨K * C, fun n ↦ by grw [← map_pow, hf, hC n]⟩

/-- Power boundedness is preserved by continuous algebra homomorphisms. -/
protected theorem map {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 A]
    [SeminormedRing B] [NormedAlgebra 𝕜 B] (ha : IsPowerBounded a) (f : A →A[𝕜] B) :
    IsPowerBounded (f a) :=
  ha.map_of_bound f (norm_nonneg _) f.toContinuousLinearMap.le_opNorm

theorem gelfandRadius_le_one (ha : IsPowerBounded a) : gelfandRadius a ≤ 1 := by
  obtain ⟨C, hC⟩ := ha
  exact gelfandRadius_le_of_bound zero_le_one (C := C) (by simpa using hC)

theorem of_gelfandRadius_lt_one (ha : gelfandRadius a < 1) : IsPowerBounded a := by
  obtain ⟨C, -, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a ha
  exact ⟨C, by simpa using hC⟩

end IsPowerBounded

@[simp]
theorem isPowerBounded_neg_iff : IsPowerBounded (-a) ↔ IsPowerBounded a := by
  have (n : ℕ) : ‖(-a) ^ n‖ = ‖a ^ n‖ := by
    rcases neg_one_pow_eq_or A n with h | h <;> simp [neg_pow a, h]
  simp [IsPowerBounded, this]

@[simp]
theorem isPowerBounded_star_iff [StarRing A] [NormedStarGroup A] :
    IsPowerBounded (star a) ↔ IsPowerBounded a := by
  simp [IsPowerBounded, ← star_pow]

/-- Power boundedness is invariant under powers. -/
theorem isPowerBounded_pow_iff {k : ℕ} (hk : k ≠ 0) :
    IsPowerBounded (a ^ k) ↔ IsPowerBounded a := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C * ∑ i ∈ Finset.range k, ‖a ^ i‖, fun n ↦ ?_⟩, fun h ↦ h.pow k⟩
  have hr : ‖a ^ (n % k)‖ ≤ ∑ i ∈ Finset.range k, ‖a ^ i‖ :=
    Finset.single_le_sum (f := fun i ↦ ‖a ^ i‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (n.mod_lt (Nat.pos_of_ne_zero hk)))
  calc ‖a ^ n‖ = ‖(a ^ k) ^ (n / k) * a ^ (n % k)‖ := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≤ C * ∑ i ∈ Finset.range k, ‖a ^ i‖ := norm_mul_le_of_le (hC _) hr

end SeminormedRing

variable [NormedRing A] {a : A}

/-- The spectral radius of a power bounded element of a Banach algebra is at most one. -/
theorem IsPowerBounded.spectralRadius_le_one (𝕜 : Type*) [NormedField 𝕜] [NormedAlgebra 𝕜 A]
    [HasSummableGeomSeries A] (ha : IsPowerBounded a) : spectralRadius 𝕜 a ≤ 1 :=
  (spectralRadius_le_gelfandRadius 𝕜 a).trans (ENNReal.ofReal_le_one.mpr ha.gelfandRadius_le_one)

/-- An element of a complex Banach algebra with spectral radius less than one is power bounded. -/
-- This fails over `ℝ`: the matrix `!![0, -2; 2, 0]` has empty real spectrum, but its powers are
-- unbounded. It also fails for spectral radius equal to one: the powers of the matrix
-- `!![1, 1; 0, 1]` are unbounded.
theorem IsPowerBounded.of_spectralRadius_lt_one [NormedAlgebra ℂ A] [CompleteSpace A]
    (ha : spectralRadius ℂ a < 1) : IsPowerBounded a :=
  .of_gelfandRadius_lt_one <| by
    rwa [spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one] at ha
