/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.MeasureTheory.Measure.Coupling
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Kantorovich optimal transport problem and attainment of optimal couplings

This file establishes lower semicontinuity of the Lebesgue integral functional
`μ ↦ ∫⁻ x, f x ∂(μ : Measure Ω)` for lower semicontinuous costs `f : Ω → ℝ≥0∞` via monotone
dyadic open-superlevel approximation, defines the Kantorovich optimal transport cost
`MeasureTheory.ProbabilityMeasure.optimalTransportCost`, and proves the existence of an optimal
coupling on tight marginal pairs and on Polish Borel spaces (Villani Theorem 4.1).

## Main definitions

* `MeasureTheory.ProbabilityMeasure.optimalTransportCost c μ ν`: The Kantorovich optimal transport
  cost `⨅ π ∈ couplings μ ν, ∫⁻ z, c z ∂(π : Measure (α × β))`.

## Main results

* `MeasureTheory.ProbabilityMeasure.lowerSemicontinuous_apply_of_isOpen`: For any open set `G`,
  the evaluation map `μ ↦ (μ : Measure Ω) G` is weakly lower semicontinuous.
* `MeasureTheory.ProbabilityMeasure.lowerSemicontinuous_lintegral`: For any lower semicontinuous
  `f : Ω → ℝ≥0∞`, the map `μ ↦ ∫⁻ x, f x ∂(μ : Measure Ω)` is weakly lower semicontinuous
  (Villani Lemma 4.3; Ambrosio–Gigli–Savaré Lemma 5.1.7).
* `MeasureTheory.ProbabilityMeasure.exists_optimal_coupling_of_tight`: For tight marginals on
  Hausdorff Borel spaces with outer approximations of closed sets and a lower semicontinuous
  cost `c : α × β → ℝ≥0∞`, the Kantorovich infimum is attained by a coupling `π ∈ couplings μ ν`.
* `MeasureTheory.ProbabilityMeasure.exists_optimal_coupling`: On Polish Borel spaces, every lower
  semicontinuous cost `c : α × β → ℝ≥0∞` admits an optimal coupling (Villani Theorem 4.1, using
  compactness of couplings as in Ambrosio–Gigli–Savaré Lemma 5.2.2).

## References

* {cite "kantorovich1942"}[L. V. Kantorovich, _On the translocation of masses_]
* {cite "villani2009"}[C. Villani, _Optimal Transport: Old and New_],
  Lemma 4.3 and Theorem 4.1
* {cite "ags2008"}[L. Ambrosio, N. Gigli, G. Savaré, _Gradient Flows_],
  Lemma 5.1.7 and Lemma 5.2.2
-/

@[expose] public section

open scoped ENNReal NNReal

namespace MeasureTheory

namespace ProbabilityMeasure

section LowerSemicontinuity

/-- Multiplying a lower semicontinuous `ℝ≥0∞`-valued function by a constant preserves lower
semicontinuity. -/
private lemma lowerSemicontinuous_const_mul {X : Type*} [TopologicalSpace X]
    {g : X → ℝ≥0∞} (hg : LowerSemicontinuous g) (c : ℝ≥0∞) :
    LowerSemicontinuous (fun x ↦ c * g x) := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : (fun x ↦ (0 : ℝ≥0∞) * g x) = fun _ ↦ 0 := funext fun _ ↦ zero_mul _
    rw [h0]
    exact lowerSemicontinuous_const
  · by_cases hctop : c = ⊤
    · subst hctop
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro y
      by_cases hy : y = ⊤
      · subst hy
        have hpre : (fun x ↦ (⊤ : ℝ≥0∞) * g x) ⁻¹' Set.Ioi ⊤ = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioi, not_top_lt, Set.mem_empty_iff_false]
        rw [hpre]
        exact isOpen_empty
      · have hpre : (fun x ↦ (⊤ : ℝ≥0∞) * g x) ⁻¹' Set.Ioi y = g ⁻¹' Set.Ioi 0 := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Ioi]
          constructor
          · intro h
            by_contra h0
            have hg0 : g x = 0 := le_antisymm (le_of_not_gt h0) zero_le
            rw [hg0, mul_zero] at h
            exact not_lt_of_ge zero_le h
          · intro h
            rw [ENNReal.top_mul h.ne']
            exact lt_top_iff_ne_top.mpr hy
        rw [hpre]
        exact hg.isOpen_preimage 0
    · rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro y
      have hpre : (fun x ↦ c * g x) ⁻¹' Set.Ioi y = g ⁻¹' Set.Ioi (y / c) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi]
        rw [mul_comm, ← ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)]
      rw [hpre]
      exact hg.isOpen_preimage (y / c)

/-- For any open set `G`, the map `μ ↦ (μ : Measure Ω) G` is lower semicontinuous on
`ProbabilityMeasure Ω` (an immediate consequence of the Portmanteau theorem). -/
lemma lowerSemicontinuous_apply_of_isOpen
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {G : Set Ω} (hG : IsOpen G) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure Ω ↦ (μ : Measure Ω) G) :=
  lowerSemicontinuous_iff_le_liminf.mpr fun _ ↦
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto Filter.tendsto_id hG

/-- The `n`-th dyadic open-superlevel approximation of a function `f : Ω → ℝ≥0∞`:
`∑ k ∈ Finset.range (n * 2 ^ n), (2 ^ n)⁻¹ * Set.indicator (f ⁻¹' Set.Ioi ((k + 1) / 2 ^ n)) 1 x`.
For lower semicontinuous `f`, each superlevel set is open and `dyadicLSCApprox f n` increases
monotonically to `f`. -/
private noncomputable def dyadicLSCApprox {Ω : Type*} (f : Ω → ℝ≥0∞) (n : ℕ) (x : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n * 2 ^ n),
    ((2 : ℝ≥0∞) ^ n)⁻¹ *
      Set.indicator (f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)) 1 x

/-- Each dyadic open-superlevel approximation of a lower semicontinuous function is measurable. -/
private lemma dyadicLSCApprox_measurable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {f : Ω → ℝ≥0∞} (hf : LowerSemicontinuous f) (n : ℕ) :
    Measurable (dyadicLSCApprox f n) := by
  unfold dyadicLSCApprox
  refine Finset.measurable_sum (Finset.range (n * 2 ^ n)) fun k _ ↦ ?_
  exact (measurable_one.indicator (hf.isOpen_preimage _).measurableSet).const_mul _

/-- Summing adjacent pairs `(2 * k, 2 * k + 1)` over `Finset.range m` equals summing over
`Finset.range (2 * m)`. -/
private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) = ∑ j ∈ Finset.range (2 * m), g j := by
  induction m with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [Finset.sum_range_succ, ih, h2, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

/-- The dyadic open-superlevel approximations `dyadicLSCApprox f` are monotone in `n`. -/
private lemma dyadicLSCApprox_mono {Ω : Type*} (f : Ω → ℝ≥0∞) :
    Monotone (dyadicLSCApprox f) := by
  refine monotone_nat_of_le_succ fun n x ↦ ?_
  unfold dyadicLSCApprox
  have h2ne0 : (2 : ℝ≥0∞) ^ n ≠ 0 := ENNReal.pow_ne_zero two_ne_zero n
  have h2top : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hinv : ((2 : ℝ≥0∞) ^ n)⁻¹ =
      ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ + ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := by
    rw [pow_succ, ENNReal.mul_inv (Or.inl h2ne0) (Or.inl h2top), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  have hstep : ∀ k : ℕ,
      ((2 : ℝ≥0∞) ^ n)⁻¹ *
        Set.indicator (f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)) 1 x ≤
      ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ *
        Set.indicator (f ⁻¹' Set.Ioi (((2 * k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1))) 1 x +
      ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ *
        Set.indicator
          (f ⁻¹' Set.Ioi (((2 * k + 1 + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1))) 1 x := by
    intro k
    have hthresh_eq :
        (((2 * k + 1 + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) =
        (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) := by
      have hnat : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [hnat, Nat.cast_mul, Nat.cast_ofNat, pow_succ',
        ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top]
    have hthresh_le :
        (((2 * k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) ≤
        (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) := by
      rw [← hthresh_eq]
      exact ENNReal.div_le_div (Nat.cast_le.mpr (by omega)) le_rfl
    have hsub : f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) ⊆
        f ⁻¹' Set.Ioi (((2 * k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1)) :=
      fun _ hy ↦ lt_of_le_of_lt hthresh_le hy
    rw [hthresh_eq, hinv, add_mul]
    exact add_le_add
      (mul_le_mul_right (Set.indicator_le_indicator_apply_of_subset hsub zero_le) _)
      le_rfl
  calc
    ∑ k ∈ Finset.range (n * 2 ^ n),
        ((2 : ℝ≥0∞) ^ n)⁻¹ *
          Set.indicator (f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)) 1 x
      ≤ ∑ k ∈ Finset.range (n * 2 ^ n),
          (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ *
            Set.indicator
              (f ⁻¹' Set.Ioi (((2 * k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1))) 1 x +
          ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ *
            Set.indicator
              (f ⁻¹' Set.Ioi (((2 * k + 1 + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1))) 1 x) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ∑ j ∈ Finset.range (2 * (n * 2 ^ n)),
          ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ *
            Set.indicator (f ⁻¹' Set.Ioi (((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1))) 1 x :=
        sum_range_two_mul
          (fun j ↦ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ *
            Set.indicator (f ⁻¹' Set.Ioi (((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1))) 1 x)
          (n * 2 ^ n)
    _ ≤ ∑ j ∈ Finset.range ((n + 1) * 2 ^ (n + 1)),
          ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ *
            Set.indicator (f ⁻¹' Set.Ioi (((j + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n + 1))) 1 x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_)
          (fun _ _ _ ↦ zero_le)
        calc 2 * (n * 2 ^ n) = n * (2 * 2 ^ n) := by ring
          _ ≤ (n + 1) * (2 * 2 ^ n) := Nat.mul_le_mul_right (2 * 2 ^ n) (Nat.le_succ n)
          _ = (n + 1) * 2 ^ (n + 1) := by rw [pow_succ']

/-- Every dyadic open-superlevel approximation lies pointwise below `f`. -/
private lemma dyadicLSCApprox_le {Ω : Type*} (f : Ω → ℝ≥0∞) (n : ℕ) (x : Ω) :
    dyadicLSCApprox f n x ≤ f x := by
  classical
  unfold dyadicLSCApprox
  let S : Finset ℕ := (Finset.range (n * 2 ^ n)).filter
    fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f x
  have hsum :
      ∑ k ∈ Finset.range (n * 2 ^ n),
        ((2 : ℝ≥0∞) ^ n)⁻¹ *
          Set.indicator (f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)) 1 x =
      (S.card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
    have hterm : ∀ k ∈ Finset.range (n * 2 ^ n),
        ((2 : ℝ≥0∞) ^ n)⁻¹ *
          Set.indicator (f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)) 1 x =
        if ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f x then ((2 : ℝ≥0∞) ^ n)⁻¹ else 0 := by
      intro k _
      by_cases hk : ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f x
      · have hmem : x ∈ f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) := hk
        rw [Set.indicator_of_mem hmem 1, Pi.one_apply, mul_one]
        simp only [hk, ↓reduceIte]
      · have hmem : x ∉ f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) := hk
        rw [Set.indicator_of_notMem hmem 1, mul_zero]
        simp only [hk, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← div_eq_mul_inv]
  rw [hsum]
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
    exact zero_le
  · let m := S.max' hS
    have hm : m ∈ S := S.max'_mem hS
    have hsub : S ⊆ Finset.range (m + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (S.le_max' k hk))
    have hcard : S.card ≤ m + 1 := by
      calc S.card ≤ (Finset.range (m + 1)).card := Finset.card_le_card hsub
        _ = m + 1 := Finset.card_range (m + 1)
    have hlt : ((m + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f x :=
      (Finset.mem_filter.mp hm).2
    exact (ENNReal.div_le_div (Nat.cast_le.mpr hcard) le_rfl).trans hlt.le

/-- The dyadic open-superlevel approximations converge pointwise upward to `f`. -/
private lemma iSup_dyadicLSCApprox {Ω : Type*} (f : Ω → ℝ≥0∞) (x : Ω) :
    ⨆ n : ℕ, dyadicLSCApprox f n x = f x := by
  refine le_antisymm (iSup_le fun n ↦ dyadicLSCApprox_le f n x) ?_
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  obtain ⟨s, hrs, hsf⟩ := exists_between hr
  lift s to ℝ≥0 using ne_top_of_lt hsf
  have hrs_real : (r : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hrs)
  have hdiff_pos : (0 : ℝ) < (s : ℝ) - (r : ℝ) := sub_pos.mpr hrs_real
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (s : ℝ)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (((s : ℝ) - (r : ℝ))⁻¹)
  let n : ℕ := max n₁ n₂
  have hn_s : (s : ℝ) ≤ (n : ℝ) := hn₁.trans (Nat.cast_le.mpr (le_max_left n₁ n₂))
  have hn_inv : ((s : ℝ) - (r : ℝ))⁻¹ < (2 : ℝ) ^ n := by
    calc ((s : ℝ) - (r : ℝ))⁻¹ < (n₂ : ℝ) := hn₂
      _ ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right n₁ n₂)
      _ < ((2 ^ n : ℕ) : ℝ) := Nat.cast_lt.mpr n.lt_two_pow_self
      _ = (2 : ℝ) ^ n := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have h1_lt : (1 : ℝ) < (s : ℝ) * (2 : ℝ) ^ n - (r : ℝ) * (2 : ℝ) ^ n := by
    have hmul := mul_lt_mul_of_pos_left hn_inv hdiff_pos
    rwa [mul_inv_cancel₀ hdiff_pos.ne', sub_mul] at hmul
  let m : ℕ := ⌊(r : ℝ) * (2 : ℝ) ^ n⌋₊ + 1
  have hm_gt : (r : ℝ) * (2 : ℝ) ^ n < (m : ℝ) := by
    dsimp only [m]
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one ((r : ℝ) * (2 : ℝ) ^ n)
  have hm_lt : (m : ℝ) < (s : ℝ) * (2 : ℝ) ^ n := by
    have hfl : (⌊(r : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg r.coe_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n))
    have hm_cast : (m : ℝ) = (⌊(r : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) + 1 := by
      dsimp only [m]
      rw [Nat.cast_add, Nat.cast_one]
    calc (m : ℝ) = (⌊(r : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) + 1 := hm_cast
      _ ≤ (r : ℝ) * (2 : ℝ) ^ n + 1 := add_le_add_left hfl 1
      _ < (r : ℝ) * (2 : ℝ) ^ n + ((s : ℝ) * (2 : ℝ) ^ n - (r : ℝ) * (2 : ℝ) ^ n) :=
          add_lt_add_right h1_lt _
      _ = (s : ℝ) * (2 : ℝ) ^ n := by ring
  have hm_le_range : m ≤ n * 2 ^ n := by
    have hlt_nat : (m : ℝ) < ((n * 2 ^ n : ℕ) : ℝ) := by
      calc (m : ℝ) < (s : ℝ) * (2 : ℝ) ^ n := hm_lt
        _ ≤ (n : ℝ) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hn_s (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
        _ = ((n * 2 ^ n : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (Nat.cast_lt.mp hlt_nat).le
  have h2ne0 : (2 : ℝ≥0∞) ^ n ≠ 0 := ENNReal.pow_ne_zero two_ne_zero n
  have h2top : (2 : ℝ≥0∞) ^ n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hr_le_div : (r : ℝ≥0∞) ≤ (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl h2ne0) (Or.inl h2top)]
    have hnn : r * (2 : ℝ≥0) ^ n ≤ (m : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat 2,
        NNReal.coe_natCast]
      exact hm_gt.le
    calc (r : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n
        = ((r * (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat 2]
      _ ≤ ((m : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hnn
      _ = (m : ℝ≥0∞) := ENNReal.coe_natCast m
  have hdiv_lt_s : (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < (s : ℝ≥0∞) := by
    rw [ENNReal.div_lt_iff (Or.inl h2ne0) (Or.inl h2top)]
    have hnn : (m : ℝ≥0) < s * (2 : ℝ≥0) ^ n := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat 2,
        NNReal.coe_natCast]
      exact hm_lt
    calc (m : ℝ≥0∞) = ((m : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_natCast m).symm
      _ < ((s * (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hnn
      _ = (s : ℝ≥0∞) * (2 : ℝ≥0∞) ^ n := by
          rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat 2]
  refine le_iSup_of_le n ?_
  unfold dyadicLSCApprox
  calc (r : ℝ≥0∞)
      ≤ (m : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := hr_le_div
    _ = ∑ _k ∈ Finset.range m, ((2 : ℝ≥0∞) ^ n)⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← div_eq_mul_inv]
    _ = ∑ k ∈ Finset.range m,
          ((2 : ℝ≥0∞) ^ n)⁻¹ *
            Set.indicator (f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)) 1 x := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle : k + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        have hlt_fx : ((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n < f x :=
          (ENNReal.div_le_div (Nat.cast_le.mpr hkle) le_rfl).trans_lt (hdiv_lt_s.trans hsf)
        have hmem : x ∈ f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n) := hlt_fx
        rw [Set.indicator_of_mem hmem 1, Pi.one_apply, mul_one]
    _ ≤ ∑ k ∈ Finset.range (n * 2 ^ n),
          ((2 : ℝ≥0∞) ^ n)⁻¹ *
            Set.indicator (f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)) 1 x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le_range)
          (fun _ _ _ ↦ zero_le)

/-- *Villani Lemma 4.3 / Ambrosio–Gigli–Savaré Lemma 5.1.7*: If `f : Ω → ℝ≥0∞` is lower
semicontinuous, then the functional `μ ↦ ∫⁻ x, f x ∂(μ : Measure Ω)` is lower semicontinuous on
`ProbabilityMeasure Ω` with respect to the weak topology. -/
theorem lowerSemicontinuous_lintegral
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {f : Ω → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure Ω ↦ ∫⁻ x, f x ∂(μ : Measure Ω)) := by
  have hrep : (fun μ : ProbabilityMeasure Ω ↦ ∫⁻ x, f x ∂(μ : Measure Ω)) =
      fun μ : ProbabilityMeasure Ω ↦ ⨆ n : ℕ, ∫⁻ x, dyadicLSCApprox f n x ∂(μ : Measure Ω) := by
    funext μ
    calc ∫⁻ x, f x ∂(μ : Measure Ω)
        = ∫⁻ x, ⨆ n : ℕ, dyadicLSCApprox f n x ∂(μ : Measure Ω) :=
          lintegral_congr fun x ↦ (iSup_dyadicLSCApprox f x).symm
      _ = ⨆ n : ℕ, ∫⁻ x, dyadicLSCApprox f n x ∂(μ : Measure Ω) :=
          lintegral_iSup (dyadicLSCApprox_measurable hf) (dyadicLSCApprox_mono f)
  rw [hrep]
  refine lowerSemicontinuous_iSup fun n ↦ ?_
  have hstep : (fun μ : ProbabilityMeasure Ω ↦ ∫⁻ x, dyadicLSCApprox f n x ∂(μ : Measure Ω)) =
      fun μ : ProbabilityMeasure Ω ↦ ∑ k ∈ Finset.range (n * 2 ^ n), ((2 : ℝ≥0∞) ^ n)⁻¹ *
        (μ : Measure Ω) (f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)) := by
    funext μ
    unfold dyadicLSCApprox
    rw [lintegral_finsetSum (Finset.range (n * 2 ^ n)) fun k _ ↦
      (measurable_one.indicator (hf.isOpen_preimage _).measurableSet).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmeas : MeasurableSet (f ⁻¹' Set.Ioi (((k + 1 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n)) :=
      (hf.isOpen_preimage _).measurableSet
    rw [lintegral_const_mul _ (measurable_one.indicator hmeas), lintegral_indicator_one hmeas]
  rw [hstep]
  refine lowerSemicontinuous_sum fun k _ ↦ ?_
  exact lowerSemicontinuous_const_mul
    (lowerSemicontinuous_apply_of_isOpen (hf.isOpen_preimage _)) _

end LowerSemicontinuity

section Kantorovich

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The Kantorovich optimal transport cost between probability measures `μ` and `ν` with respect
to a cost function `c : α × β → ℝ≥0∞`. -/
noncomputable def optimalTransportCost (c : α × β → ℝ≥0∞)
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) : ℝ≥0∞ :=
  ⨅ π ∈ ProbabilityMeasure.couplings μ ν, ∫⁻ z, c z ∂(π : Measure (α × β))

/-- The optimal transport cost is bounded above by the cost of any coupling `π ∈ couplings μ ν`. -/
lemma optimalTransportCost_le {c : α × β → ℝ≥0∞}
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}
    {π : ProbabilityMeasure (α × β)} (hπ : π ∈ ProbabilityMeasure.couplings μ ν) :
    optimalTransportCost c μ ν ≤ ∫⁻ z, c z ∂(π : Measure (α × β)) :=
  biInf_le (fun π : ProbabilityMeasure (α × β) ↦ ∫⁻ z, c z ∂(π : Measure (α × β))) hπ

/-- A lower bound `r` lies below `optimalTransportCost c μ ν` iff it lies below the transport cost
of every coupling `π ∈ couplings μ ν`. -/
lemma le_optimalTransportCost_iff {c : α × β → ℝ≥0∞}
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β} {r : ℝ≥0∞} :
    r ≤ optimalTransportCost c μ ν ↔
      ∀ π ∈ ProbabilityMeasure.couplings μ ν, r ≤ ∫⁻ z, c z ∂(π : Measure (α × β)) :=
  le_iInf₂_iff

/-- The optimal transport cost is at most the cost of the independent product coupling
`μ.prod ν`. -/
lemma optimalTransportCost_le_prod {c : α × β → ℝ≥0∞}
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    optimalTransportCost c μ ν ≤
      ∫⁻ z, c z ∂((μ.prod ν : ProbabilityMeasure (α × β)) : Measure (α × β)) :=
  optimalTransportCost_le (prod_mem_couplings μ ν)

/-- The optimal transport cost is monotone in the cost function. -/
lemma optimalTransportCost_mono {c₁ c₂ : α × β → ℝ≥0∞}
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β} (h : c₁ ≤ c₂) :
    optimalTransportCost c₁ μ ν ≤ optimalTransportCost c₂ μ ν :=
  iInf₂_mono fun _ _ ↦ lintegral_mono h

/-- Pushing a coupling `π ∈ couplings μ ν` forward along `Prod.swap` bounds the swapped optimal
transport cost above by `∫⁻ z, c z ∂π`. -/
private lemma optimalTransportCost_swap_le_lintegral {c : α × β → ℝ≥0∞}
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β} {π : ProbabilityMeasure (α × β)}
    (hπ : π ∈ ProbabilityMeasure.couplings μ ν) :
    optimalTransportCost (fun z : β × α ↦ c z.swap) ν μ ≤
      ∫⁻ z, c z ∂(π : Measure (α × β)) := by
  have hswap : π.map Prod.swap ∈ ProbabilityMeasure.couplings ν μ := swap_mem_couplings hπ
  refine (optimalTransportCost_le hswap).trans_eq ?_
  change ∫⁻ z, c z.swap ∂((π : Measure (α × β)).map MeasurableEquiv.prodComm) = _
  rw [lintegral_map_equiv]
  change ∫⁻ z, c z.swap.swap ∂(π : Measure (α × β)) = _
  simp only [Prod.swap_swap]

/-- Swapping coordinates in a cost function and swapping the two marginals leaves the optimal
transport cost unchanged. -/
lemma optimalTransportCost_swap {c : α × β → ℝ≥0∞}
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β} :
    optimalTransportCost (fun z : β × α ↦ c z.swap) ν μ = optimalTransportCost c μ ν := by
  apply le_antisymm
  · exact le_optimalTransportCost_iff.mpr fun _ hπ ↦
      optimalTransportCost_swap_le_lintegral hπ
  · refine le_optimalTransportCost_iff.mpr fun π hπ ↦ ?_
    have hle : optimalTransportCost (fun z : α × β ↦ c z.swap.swap) μ ν ≤
        ∫⁻ z, c z.swap ∂(π : Measure (β × α)) :=
      optimalTransportCost_swap_le_lintegral (c := fun z : β × α ↦ c z.swap) hπ
    have hfun : (fun z : α × β ↦ c z.swap.swap) = c := funext fun z ↦ by rw [Prod.swap_swap]
    rwa [hfun] at hle

/-- If `π ∈ couplings μ ν` minimizes the transport cost over `couplings μ ν`, then its cost equals
`optimalTransportCost c μ ν`. -/
private lemma optimalTransportCost_eq_of_isMinOn {c : α × β → ℝ≥0∞}
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β} {π : ProbabilityMeasure (α × β)}
    (hπ : π ∈ ProbabilityMeasure.couplings μ ν)
    (hmin : IsMinOn (fun π' : ProbabilityMeasure (α × β) ↦ ∫⁻ z, c z ∂(π' : Measure (α × β)))
      (ProbabilityMeasure.couplings μ ν) π) :
    ∫⁻ z, c z ∂(π : Measure (α × β)) = optimalTransportCost c μ ν :=
  le_antisymm
    (le_optimalTransportCost_iff.mpr fun π' hπ' ↦ isMinOn_iff.mp hmin π' hπ')
    (optimalTransportCost_le hπ)

/-- If `{μ}` and `{ν}` are tight on Hausdorff Borel spaces with outer approximations of closed sets
and `c : α × β → ℝ≥0∞` is lower semicontinuous, then there exists a coupling `π ∈ couplings μ ν`
attaining `optimalTransportCost c μ ν`. -/
theorem exists_optimal_coupling_of_tight
    [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] [BorelSpace α] [BorelSpace β] [BorelSpace (α × β)]
    [HasOuterApproxClosed α] [HasOuterApproxClosed β] [HasOuterApproxClosed (α × β)]
    {c : α × β → ℝ≥0∞} (hc : LowerSemicontinuous c)
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}
    (hμ : IsTightMeasureSet {(μ : Measure α)}) (hν : IsTightMeasureSet {(ν : Measure β)}) :
    ∃ π ∈ ProbabilityMeasure.couplings μ ν,
      ∫⁻ z, c z ∂(π : Measure (α × β)) = optimalTransportCost c μ ν := by
  have hcomp : IsCompact (ProbabilityMeasure.couplings μ ν) :=
    isCompact_couplings_of_tight hμ hν
  have hlsc : LowerSemicontinuous
      (fun π : ProbabilityMeasure (α × β) ↦ ∫⁻ z, c z ∂(π : Measure (α × β))) :=
    lowerSemicontinuous_lintegral hc
  obtain ⟨π, hπ, hmin⟩ :=
    (hlsc.lowerSemicontinuousOn (ProbabilityMeasure.couplings μ ν)).exists_isMinOn
      (couplings_nonempty μ ν) hcomp
  exact ⟨π, hπ, optimalTransportCost_eq_of_isMinOn hπ hmin⟩

/-- *Kantorovich attainment (Villani Theorem 4.1)*: On Polish Borel spaces, for any lower
semicontinuous cost `c : α × β → ℝ≥0∞` and any probability measures `μ` and `ν`, there exists an
optimal coupling `π ∈ couplings μ ν` achieving `optimalTransportCost c μ ν` (combining lower
semicontinuity with compactness of couplings as in Ambrosio–Gigli–Savaré Lemma 5.2.2). -/
theorem exists_optimal_coupling
    [TopologicalSpace α] [TopologicalSpace β]
    [PolishSpace α] [PolishSpace β] [BorelSpace α] [BorelSpace β]
    {c : α × β → ℝ≥0∞} (hc : LowerSemicontinuous c)
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    ∃ π ∈ ProbabilityMeasure.couplings μ ν,
      ∫⁻ z, c z ∂(π : Measure (α × β)) = optimalTransportCost c μ ν :=
  exists_optimal_coupling_of_tight hc isTightMeasureSet_singleton isTightMeasureSet_singleton

end Kantorovich

end ProbabilityMeasure

end MeasureTheory
