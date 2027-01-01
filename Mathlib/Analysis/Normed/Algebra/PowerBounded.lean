/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.RangeBounded
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Bornology.PowerBounded

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Power bounded elements

An element `a` of a seminormed ring is *power bounded* if the norms `‖a ^ n‖` are bounded uniformly
in `n : ℕ`. This is the general notion `IsPowerBounded` from
`Mathlib/Topology/Bornology/PowerBounded.lean` applied to the metric bornology.

## Main statements

* `isPowerBounded_iff_exists_norm_pow_le`: an element is power bounded if and only if the norms of
  its powers are uniformly bounded.
* `IsPowerBounded.map_continuousAlgHom`: power boundedness is preserved by continuous algebra
  homomorphisms.
* `IsTopologicallyNilpotent.isPowerBounded`: a topologically nilpotent element is power bounded.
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

/-- An element of a seminormed ring is power bounded if and only if the norms of its powers are
uniformly bounded. -/
theorem isPowerBounded_iff_exists_norm_pow_le :
    IsPowerBounded a ↔ ∃ C : ℝ, ∀ n : ℕ, ‖a ^ n‖ ≤ C := by
  simp [isPowerBounded_iff_isBounded_range, isBounded_iff_forall_norm_le]

alias ⟨IsPowerBounded.exists_norm_pow_le, _⟩ := isPowerBounded_iff_exists_norm_pow_le

namespace IsPowerBounded

theorem of_norm_pow_le {C : ℝ} (h : ∀ n : ℕ, ‖a ^ n‖ ≤ C) : IsPowerBounded a :=
  isPowerBounded_iff_exists_norm_pow_le.2 ⟨C, h⟩

theorem of_norm_le_one (ha : ‖a‖ ≤ 1) : IsPowerBounded a := by
  refine of_norm_pow_le (C := max ‖(1 : A)‖ 1) fun n ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · grw [norm_pow_le' a hn, pow_le_one₀ (norm_nonneg a) ha]
    exact le_max_right _ _

protected theorem smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] {c : 𝕜}
    (ha : IsPowerBounded a) (hc : ‖c‖ ≤ 1) : IsPowerBounded (c • a) := by
  obtain ⟨C, hC⟩ := ha.exists_norm_pow_le
  refine of_norm_pow_le (C := C) fun n ↦ ?_
  rw [smul_pow, norm_smul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg c) hc)).trans (hC n)

/-- Power boundedness is preserved by bounded multiplicative maps, which need not be linear. See
`IsPowerBounded.map_continuousAlgHom` for a version for continuous algebra homomorphisms. -/
theorem map_of_bound {B F : Type*} [SeminormedRing B] [FunLike F A B] [MonoidHomClass F A B]
    (ha : IsPowerBounded a) (f : F) {K : ℝ} (hf : ∀ x, ‖f x‖ ≤ K * ‖x‖) :
    IsPowerBounded (f a) :=
  .of_isRangeBounded_powersHom <| by
    rw [← MonoidHom.comp_powersHom]
    exact ha.isRangeBounded_powersHom.map_of_bound _ hf

/-- Power boundedness is preserved by continuous algebra homomorphisms. -/
theorem map_continuousAlgHom {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 A]
    [SeminormedRing B] [NormedAlgebra 𝕜 B] (ha : IsPowerBounded a) (f : A →A[𝕜] B) :
    IsPowerBounded (f a) :=
  .of_isRangeBounded_powersHom <| by
    rw [← MonoidHom.comp_powersHom]
    exact ha.isRangeBounded_powersHom.map_continuousAlgHom f

theorem gelfandRadius_le_one (ha : IsPowerBounded a) : gelfandRadius a ≤ 1 := by
  obtain ⟨C, hC⟩ := ha.exists_norm_pow_le
  exact gelfandRadius_le_of_bound zero_le_one (by simpa using hC)

theorem of_gelfandRadius_lt_one (ha : gelfandRadius a < 1) : IsPowerBounded a := by
  obtain ⟨C, -, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a ha
  exact of_norm_pow_le (by simpa using hC)

end IsPowerBounded

/-- A topologically nilpotent element of a seminormed ring is power bounded. -/
theorem IsTopologicallyNilpotent.isPowerBounded (ha : IsTopologicallyNilpotent a) :
    IsPowerBounded a :=
  Metric.isBounded_range_of_tendsto _ ha

@[simp]
theorem isPowerBounded_neg_iff : IsPowerBounded (-a) ↔ IsPowerBounded a := by
  have (n : ℕ) : ‖(-a) ^ n‖ = ‖a ^ n‖ := by
    rcases neg_one_pow_eq_or A n with h | h <;> simp [neg_pow a, h]
  simp [isPowerBounded_iff_exists_norm_pow_le, this]

@[simp]
theorem isPowerBounded_star_iff [StarRing A] [NormedStarGroup A] :
    IsPowerBounded (star a) ↔ IsPowerBounded a := by
  simp [isPowerBounded_iff_exists_norm_pow_le, ← star_pow]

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
