/-
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.LocallyFinsupp

import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
# The Divisor of a meromorphic function

This file defines the divisor of a meromorphic function and proves the most basic lemmas about those
divisors. The lemma `MeromorphicOn.divisor_restrict` guarantees compatibility between restrictions
of divisors and of meromorphic functions to subsets of their domain of definition.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U : Set 𝕜} {z : 𝕜}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

open Filter Function Metric

open scoped Topology

namespace MeromorphicOn

/-!
## Definition of the Divisor
-/

open scoped Classical in
/--
The divisor of a meromorphic function `f`, mapping a point `z` to the order of `f` at `z`, and to
zero if the order is infinite.
-/
noncomputable def divisor (f : 𝕜 → E) (U : Set 𝕜) :
    Function.locallyFinsuppWithin U ℤ where
  toFun := fun z ↦ if MeromorphicOn f U ∧ z ∈ U then (meromorphicOrderAt f z).untop₀ else 0
  supportWithinDomain' z hz := by
    by_contra h₂z
    simp [h₂z] at hz
  supportLocallyFiniteWithinDomain' := by
    simp_all only [Function.support_subset_iff, ne_eq, ite_eq_right_iff, WithTop.untop₀_eq_zero,
      and_imp, Classical.not_imp, not_or, implies_true,
      ← supportDiscreteWithin_iff_locallyFiniteWithin]
    by_cases hf : MeromorphicOn f U
    · filter_upwards [mem_codiscrete_subtype_iff_mem_codiscreteWithin.1
        hf.codiscrete_setOfPred_meromorphicOrderAt_eq_zero_or_top]
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
        exists_eq_right_right, Pi.ofNat_apply, ite_eq_right_iff, WithTop.untop₀_eq_zero, and_imp]
      tauto
    · simp [hf, Pi.zero_def]

open scoped Classical in
/-- Definition of the divisor -/
theorem divisor_def (f : 𝕜 → E) (U : Set 𝕜) :
    divisor f U z = if MeromorphicOn f U ∧ z ∈ U then (meromorphicOrderAt f z).untop₀ else 0 :=
  rfl

/--
Simplifier lemma: on `U`, the divisor of a function `f` that is meromorphic on `U` evaluates to
`order.untop₀`.
-/
@[simp]
lemma divisor_apply {f : 𝕜 → E} (hf : MeromorphicOn f U) (hz : z ∈ U) :
    divisor f U z = (meromorphicOrderAt f z).untop₀ := by simp_all [MeromorphicOn.divisor_def]

/-- The divisor of a function `f` evaluates to zero if `f` is not meromorphic. -/
@[simp] theorem divisor_eq_zero_of_not_meromorphicOn {f : 𝕜 → E} (hf : ¬ MeromorphicOn f U) :
    divisor f U = 0 := by
  unfold divisor
  aesop

protected lemma _root_.AnalyticAt.divisor_apply {f : 𝕜 → E} (hfU : MeromorphicOn f U)
    (hz : z ∈ U) (hfz : AnalyticAt 𝕜 f z) :
    divisor f U z = analyticOrderNatAt f z := by
  rw [hfU.divisor_apply hz, hfz.meromorphicOrderAt_eq, analyticOrderNatAt]
  cases analyticOrderAt f z <;> simp

theorem _root_.AnalyticAt.divisor_eq_zero {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f z) (hf₀ : f z ≠ 0) :
    divisor f U z = 0 := by
  rcases em (MeromorphicOn f U ∧ z ∈ U) with ⟨hfm, hzU⟩ | h
  · simp [hf.divisor_apply hfm hzU, analyticOrderNatAt_eq_zero, hf₀]
  · simp [divisor_def, h]

theorem divisor_nonneg_of_mem_imp_analyticAt {f : 𝕜 → E} (h : z ∈ U → AnalyticAt 𝕜 f z) :
    0 ≤ divisor f U z := by
  by_cases H : MeromorphicOn f U ∧ z ∈ U
  · simp [(h H.2).divisor_apply H.1 H.2]
  · simp [divisor_def, H]

protected lemma _root_.AnalyticAt.divisor_nonneg {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f z) :
    0 ≤ divisor f U z :=
  divisor_nonneg_of_mem_imp_analyticAt fun _ ↦ hf

lemma _root_.AnalyticOnNhd.divisor_apply {f : 𝕜 → E} (hf : AnalyticOnNhd 𝕜 f U) (hz : z ∈ U) :
    divisor f U z = analyticOrderNatAt f z :=
  (hf z hz).divisor_apply hf.meromorphicOn hz

@[deprecated (since := "2026-12-25")]
alias AnalyticOnNhd.divisor_apply := _root_.AnalyticOnNhd.divisor_apply

/-- For a function analytic on a neighborhood of `U`,
the sum of its orders of vanishing over `U` is equal to the sum of the values of its divisor. -/
theorem _root_.AnalyticOnNhd.finsum_mem_analyticOrderNatAt_eq_finsum_divisor {f : 𝕜 → E}
    (hf : AnalyticOnNhd 𝕜 f U) :
    ∑ᶠ z ∈ U, (analyticOrderNatAt f z : ℤ) = ∑ᶠ z, divisor f U z := by
  classical
  refine finsum_congr fun z ↦ ?_
  by_cases hzU : z ∈ U
  · simp [hzU, hf.divisor_apply hzU]
  · simp [hzU]

/-!
## Support Properties
-/

/--
Special case of `Function.locallyFinsuppWithin.finiteSupport` that frequently shows in complex
analysis: Divisors on spheres have finite support.
-/
lemma _root_.divisor_sphere_support_finite [ProperSpace 𝕜] {f : 𝕜 → E} {R : ℝ} {c : 𝕜} :
    (divisor f (sphere c R)).support.Finite :=
  (divisor f (sphere c R)).finiteSupport (isCompact_sphere c R)

/--
If `f` is meromorphic on a compact set `U` and `V ⊆ U`, then the divisor of `f` on `V` has finite
support.
-/
lemma divisor_support_finite_of_subset {f : 𝕜 → E} {V : Set 𝕜} (hf : MeromorphicOn f U)
    (hU : IsCompact U) (hV : V ⊆ U) :
    (divisor f V).support.Finite := by
  apply ((divisor f U).finiteSupport hU).subset
  intro b hb
  rw [Function.mem_support, ne_eq, divisor_apply hf (hV ((divisor f V).supportWithinDomain hb))]
  rwa [Function.mem_support, ne_eq, divisor_apply (fun x hx ↦ hf x (hV hx))
    ((divisor f V).supportWithinDomain hb)] at hb

/-- If `f` is analytic on a neighborhood of a compact set `U`,
then `f` has only finitely many zeros of finite positive order in `U`. -/
theorem _root_.AnalyticOnNhd.finite_inter_support_analyticOrderNatAt {f : 𝕜 → E}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsCompact U) :
    (U ∩ Function.support (analyticOrderNatAt f)).Finite :=
  (divisor f U).finiteSupport hU |>.subset fun z ⟨hzU, hz⟩ ↦ by
    simpa [hf.divisor_apply hzU] using hz

/--
Special case of `MeromorphicOn.divisor_subset_finiteSupport` that frequently shows in complex
analysis, where  `U` is a closed ball and `V` is its interior.
-/
lemma divisor_ball_support_finite [ProperSpace 𝕜] {f : 𝕜 → E} {R : ℝ} {c : 𝕜}
    (hf : MeromorphicOn f (closedBall c R)) :
    (divisor f (ball c R)).support.Finite :=
  hf.divisor_support_finite_of_subset (isCompact_closedBall c R) ball_subset_closedBall

/-!
## Congruence Lemmas
-/

/--
If `f₁` is meromorphic on `U`, if `f₂` agrees with `f₁` on a codiscrete subset of `U` and outside of
`U`, then `f₁` and `f₂` induce the same divisors on `U`.
-/
theorem divisor_congr_codiscreteWithin_of_eqOn_compl {f₁ f₂ : 𝕜 → E} (hf₁ : MeromorphicOn f₁ U)
    (h₁ : f₁ =ᶠ[codiscreteWithin U] f₂) (h₂ : Set.EqOn f₁ f₂ Uᶜ) :
    divisor f₁ U = divisor f₂ U := by
  ext x
  by_cases hx : x ∈ U
  · simp only [hf₁, hx, divisor_apply, hf₁.congr_codiscreteWithin_of_eqOn_compl h₁ h₂]
    congr 1
    apply meromorphicOrderAt_congr
    simp_rw [EventuallyEq, Filter.Eventually, mem_codiscreteWithin, disjoint_principal_right] at h₁
    filter_upwards [h₁ x hx] with a ha
    simp at ha
    tauto
  · simp [hx]

/-
If two meromorphic functions agree outside a set codiscrete within a perfect set, then they define
the same divisors there.
-/
theorem divisor_of_eventuallyEq_codiscreteWithin_preperfect {f₁ f₂ : 𝕜 → E}
    (hf₁ : MeromorphicOn f₁ U) (hf₂ : MeromorphicOn f₂ U) (hU : Preperfect U)
    (h : f₁ =ᶠ[codiscreteWithin U] f₂) :
    divisor f₁ U = divisor f₂ U := by
  ext z
  by_cases hz : z ∉ U
  · simp_all
  rw [not_not] at hz
  rw [divisor_apply hf₁ hz, divisor_apply hf₂ hz]
  congr 1
  apply meromorphicOrderAt_congr
  apply (hf₁ z hz).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
    (hf₂ z hz) hz hU h

/--
If two functions differ only on a discrete set of an open, then they induce the same divisors.
-/
theorem divisor_congr_codiscreteWithin {f₁ f₂ : 𝕜 → E} (h₁ : f₁ =ᶠ[codiscreteWithin U] f₂)
    (h₂ : IsOpen U) :
    divisor f₁ U = divisor f₂ U := by
  by_cases hf₁ : MeromorphicOn f₁ U
  · ext x
    by_cases hx : x ∈ U
    · simp only [hf₁, hx, divisor_apply, hf₁.congr_codiscreteWithin h₁ h₂]
      congr 1
      apply meromorphicOrderAt_congr
      simp_rw [EventuallyEq, Filter.Eventually, mem_codiscreteWithin,
        disjoint_principal_right] at h₁
      have : U ∈ 𝓝[≠] x := by
        apply mem_nhdsWithin.mpr
        use U, h₂, hx, Set.inter_subset_left
      filter_upwards [this, h₁ x hx] with a h₁a h₂a
      simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_and] at h₂a
      tauto
    · simp [hx]
  · simp [divisor, hf₁, (meromorphicOn_congr_codiscreteWithin h₁ h₂).not.1 hf₁]

/-!
## Divisors of Analytic Functions
-/

/-- Analytic functions have non-negative divisors. -/
theorem AnalyticOnNhd.divisor_nonneg {f : 𝕜 → E} (hf : AnalyticOnNhd 𝕜 f U) :
    0 ≤ MeromorphicOn.divisor f U := by
  intro x
  by_cases hx : x ∈ U
  · simp [hf.meromorphicOn, hx, (hf x hx).meromorphicOrderAt_nonneg]
  simp [hx]

/--
The divisor of a constant function is `0`.
-/
@[simp]
theorem divisor_const (e : E) :
    divisor (fun _ ↦ e) U = 0 := by
  classical
  ext x
  simp only [divisor_def, meromorphicOrderAt_const, Function.locallyFinsuppWithin.coe_zero,
    Pi.zero_apply, ite_eq_right_iff, WithTop.untop₀_eq_zero,
    LinearOrderedAddCommGroupWithTop.top_ne_zero, imp_false, ite_eq_left_iff, WithTop.zero_ne_top,
    Decidable.not_not, and_imp]
  tauto

/--
The divisor of a constant function is `0`.
-/
@[simp]
theorem divisor_intCast (n : ℤ) :
    divisor (n : 𝕜 → 𝕜) U = 0 := divisor_const (n : 𝕜)

/--
The divisor of a constant function is `0`.
-/
@[simp]
theorem divisor_natCast (n : ℕ) :
    divisor (n : 𝕜 → 𝕜) U = 0 := divisor_const (n : 𝕜)

/--
The divisor of a constant function is `0`.
-/
@[simp] theorem divisor_ofNat (n : ℕ) :
    divisor (ofNat(n) : 𝕜 → 𝕜) U = 0 := by
  convert! divisor_const (n : 𝕜)
  simp [Semiring.toGrindSemiring_ofNat 𝕜 n]

/-!
## Behavior under Standard Operations
-/

/--
The divisor of `f₁ + f₂` is larger than or equal to the minimum of the divisors of `f₁` and `f₂`,
respectively.
-/
theorem min_divisor_le_divisor_add {f₁ f₂ : 𝕜 → E} {z : 𝕜} {U : Set 𝕜} (hf₁ : MeromorphicOn f₁ U)
    (hf₂ : MeromorphicOn f₂ U) (h₃ : meromorphicOrderAt (f₁ + f₂) z ≠ ⊤) :
    min (divisor f₁ U z) (divisor f₂ U z) ≤ divisor (f₁ + f₂) U z := by
  by_cases! hz : z ∉ U
  · simp_all
  rw [divisor_apply hf₁ hz, divisor_apply hf₂ hz, divisor_apply (hf₁.add hf₂) hz]
  by_cases h₁ : meromorphicOrderAt f₁ z = ⊤
  · simp_all
  by_cases h₂ : meromorphicOrderAt f₂ z = ⊤
  · simp_all
  rw [← WithTop.untop₀_min h₁ h₂]
  apply WithTop.untop₀_le_untop₀ h₃
  exact meromorphicOrderAt_add (hf₁ z hz) (hf₂ z hz)

/--
The pole divisor of `f₁ + f₂` is smaller than or equal to the maximum of the pole divisors of `f₁`
and `f₂`, respectively.
-/
theorem negPart_divisor_add_le_max {f₁ f₂ : 𝕜 → E} {U : Set 𝕜} (hf₁ : MeromorphicOn f₁ U)
    (hf₂ : MeromorphicOn f₂ U) :
    (divisor (f₁ + f₂) U)⁻ ≤ max (divisor f₁ U)⁻ (divisor f₂ U)⁻ := by
  intro z
  by_cases! hz : z ∉ U
  · simp [hz]
  simp only [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.max_apply]
  by_cases hf₁₂ : meromorphicOrderAt (f₁ + f₂) z = ⊤
  · simp [divisor_apply (hf₁.add hf₂) hz, hf₁₂]
  rw [← negPart_min]
  apply ((le_iff_posPart_negPart _ _).1 (min_divisor_le_divisor_add hf₁ hf₂ hf₁₂)).2

/--
The pole divisor of `f₁ + f₂` is smaller than or equal to the sum of the pole divisors of `f₁` and
`f₂`, respectively.
-/
theorem negPart_divisor_add_le_add {f₁ f₂ : 𝕜 → E} {U : Set 𝕜} (hf₁ : MeromorphicOn f₁ U)
    (hf₂ : MeromorphicOn f₂ U) :
    (divisor (f₁ + f₂) U)⁻ ≤ (divisor f₁ U)⁻ + (divisor f₂ U)⁻ := by
  calc (divisor (f₁ + f₂) U)⁻
    _ ≤ max (divisor f₁ U)⁻ (divisor f₂ U)⁻ :=
      negPart_divisor_add_le_max hf₁ hf₂
    _ ≤ (divisor f₁ U)⁻ + (divisor f₂ U)⁻ := by
      simp

/--
If the pole divisors of finitely many meromorphic functions are all bounded by a divisor `D ≥ 0`,
then so is the pole divisor of their sum. Finite-sum version of `negPart_divisor_add_le_max`.
-/
theorem negPart_divisor_sum_le {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → E}
    {D : Function.locallyFinsuppWithin U ℤ} (hD : 0 ≤ D) (hf : ∀ i ∈ s, MeromorphicOn (f i) U)
    (h : ∀ i ∈ s, (divisor (f i) U)⁻ ≤ D) :
    (divisor (∑ i ∈ s, f i) U)⁻ ≤ D := by
  classical
  induction s using Finset.induction with
  | empty => simpa [Pi.zero_def] using hD
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf h
    rw [Finset.sum_insert ha]
    exact (negPart_divisor_add_le_max hf.left (.sum hf.right)).trans
      (sup_le h.left (ih hf.right h.right))

/--
If orders are finite, the divisor of the scalar product of two meromorphic functions is the sum of
the divisors.

See `MeromorphicOn.exists_order_ne_top_iff_forall` and
`MeromorphicOn.order_ne_top_of_isPreconnected` for two convenient criteria to guarantee conditions
`h₂f₁` and `h₂f₂`.
-/
@[to_fun divisor_fun_smul]
theorem divisor_smul {f₁ : 𝕜 → 𝕜} {f₂ : 𝕜 → E} (h₁f₁ : MeromorphicOn f₁ U)
    (h₁f₂ : MeromorphicOn f₂ U) (h₂f₁ : ∀ z ∈ U, meromorphicOrderAt f₁ z ≠ ⊤)
    (h₂f₂ : ∀ z ∈ U, meromorphicOrderAt f₂ z ≠ ⊤) :
    divisor (f₁ • f₂) U = divisor f₁ U + divisor f₂ U := by
  ext z
  by_cases hz : z ∈ U
  · lift meromorphicOrderAt f₁ z to ℤ using (h₂f₁ z hz) with a₁ ha₁
    lift meromorphicOrderAt f₂ z to ℤ using (h₂f₂ z hz) with a₂ ha₂
    simp [h₁f₁, h₁f₂, h₁f₁.smul h₁f₂, hz, meromorphicOrderAt_smul (h₁f₁ z hz) (h₁f₂ z hz),
      ← ha₁, ← ha₂, ← WithTop.coe_add]
  · simp [hz]

/-- The divisor of a function is invariant when scaling of the function. -/
@[to_fun (attr := simp) divisor_fun_const_smul]
theorem divisor_const_smul {f : 𝕜 → E} {s : 𝕜} {U : Set 𝕜} (hs : s ≠ 0) :
    divisor (s • f) U = divisor f U := by
  ext z
  by_cases h₁f : MeromorphicOn f U
  · by_cases hz : z ∈ U
    · rw [divisor_apply h₁f hz, divisor_apply (by simp_all) hz]
      simp_all
    · simp_all
  · simp_all

/--
If orders are finite, the divisor of the product of two meromorphic functions is the sum of the
divisors.

See `MeromorphicOn.exists_order_ne_top_iff_forall` and
`MeromorphicOn.order_ne_top_of_isPreconnected` for two convenient criteria to guarantee conditions
`h₂f₁` and `h₂f₂`.
-/
@[to_fun divisor_fun_mul]
theorem divisor_mul {f₁ f₂ : 𝕜 → 𝕜} (h₁f₁ : MeromorphicOn f₁ U)
    (h₁f₂ : MeromorphicOn f₂ U) (h₂f₁ : ∀ z ∈ U, meromorphicOrderAt f₁ z ≠ ⊤)
    (h₂f₂ : ∀ z ∈ U, meromorphicOrderAt f₂ z ≠ ⊤) :
    divisor (f₁ * f₂) U = divisor f₁ U + divisor f₂ U := divisor_smul h₁f₁ h₁f₂ h₂f₁ h₂f₂

/--
The pole divisor of the scalar product `f₁ • f₂` is smaller than or equal to the sum of the pole
divisors of `f₁` and `f₂`, respectively. Unlike `divisor_smul`, this requires no assumption on the
finiteness of orders.
-/
@[to_fun negPart_divisor_fun_smul_le]
theorem negPart_divisor_smul_le {f₁ : 𝕜 → 𝕜} {f₂ : 𝕜 → E} (hf₁ : MeromorphicOn f₁ U)
    (hf₂ : MeromorphicOn f₂ U) :
    (divisor (f₁ • f₂) U)⁻ ≤ (divisor f₁ U)⁻ + (divisor f₂ U)⁻ := by
  intro z
  by_cases! hz : z ∉ U
  · simp [hz]
  simp only [Function.locallyFinsuppWithin.negPart_apply, Function.locallyFinsuppWithin.coe_add,
    Pi.add_apply, divisor_apply (hf₁.smul hf₂) hz, divisor_apply hf₁ hz, divisor_apply hf₂ hz,
    meromorphicOrderAt_smul (hf₁ z hz) (hf₂ z hz)]
  by_cases h₁ : meromorphicOrderAt f₁ z = ⊤
  · simp [h₁]
  by_cases h₂ : meromorphicOrderAt f₂ z = ⊤
  · simp [h₂]
  rw [WithTop.untop₀_add h₁ h₂]
  grind [negPart_def]

/--
The pole divisor of the product `f₁ * f₂` is smaller than or equal to the sum of the pole divisors
of `f₁` and `f₂`, respectively. Unlike `divisor_mul`, this requires no assumption on the finiteness
of orders.
-/
@[to_fun negPart_divisor_fun_mul_le]
theorem negPart_divisor_mul_le {f₁ f₂ : 𝕜 → 𝕜} (hf₁ : MeromorphicOn f₁ U)
    (hf₂ : MeromorphicOn f₂ U) :
    (divisor (f₁ * f₂) U)⁻ ≤ (divisor f₁ U)⁻ + (divisor f₂ U)⁻ :=
  negPart_divisor_smul_le hf₁ hf₂

open Finset in
/--
If orders are finite, the divisor of a product of meromorphic functions is the sum of the divisors.
-/
@[to_fun divisor_fun_prod]
theorem divisor_prod {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜}
    (h₁f : ∀ i ∈ s, MeromorphicOn (f i) U)
    (h₂f : ∀ i ∈ s, ∀ z ∈ U, meromorphicOrderAt (f i) z ≠ ⊤) :
    divisor (∏ i ∈ s, f i) U = ∑ i ∈ s, divisor (f i) U := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [prod_empty, sum_empty]
    exact divisor_ofNat 1
  | insert a s ha hs =>
    have (z) (hz : z ∈ U) : meromorphicOrderAt (∏ i ∈ s, f i) z ≠ ⊤ := by
      simpa [meromorphicOrderAt_prod (fun i hi ↦ h₁f i (mem_insert_of_mem hi) z hz)]
        using fun i hi ↦ h₂f i (mem_insert_of_mem hi) z hz
    rw [prod_insert ha, sum_insert ha, divisor_mul (by aesop)
        (prod (fun i hi ↦ h₁f i (mem_insert_of_mem hi)))
        (h₂f a (mem_insert_self a s)) this,
      hs (fun i hi ↦ h₁f i (mem_insert_of_mem hi))
        (fun i hi ↦ h₂f i (mem_insert_of_mem hi))]

/-- The divisor of the inverse is the negative of the divisor. -/
@[to_fun (attr := simp) divisor_fun_inv]
theorem divisor_inv {f : 𝕜 → 𝕜} :
    divisor f⁻¹ U = -divisor f U := by
  ext z
  by_cases h : MeromorphicOn f U ∧ z ∈ U
  · simp [divisor_apply, h, meromorphicOrderAt_inv]
  · simp [divisor_def, h]

/--
If `f` is meromorphic, then the divisor of `f ^ n` is `n` times the divisor of `f`.
-/
@[to_fun divisor_fun_pow]
theorem divisor_pow {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U) (n : ℕ) :
    divisor (f ^ n) U = n • divisor f U := by
  ext z
  by_cases hn : n = 0
  · simp [hn]
  by_cases hz : z ∈ U
  · simp [hf.pow, divisor_apply, meromorphicOrderAt_pow (hf z hz), hf, hz]
  · simp [hz]

/--
If `f` is meromorphic, then the divisor of `f ^ n` is `n` times the divisor of `f`.
-/
@[to_fun divisor_fun_zpow]
theorem divisor_zpow {f : 𝕜 → 𝕜} (hf : MeromorphicOn f U) (n : ℤ) :
    divisor (f ^ n) U = n • divisor f U := by
  ext z
  by_cases hn : n = 0
  · simp [hn]
  by_cases hz : z ∈ U
  · simp [hf.zpow, divisor_apply, meromorphicOrderAt_zpow (hf z hz), hf, hz]
  · simp [hz]

/--
Taking the divisor of a meromorphic function commutes with restriction.
-/
@[simp]
theorem divisor_restrict {f : 𝕜 → E} {V : Set 𝕜} (hf : MeromorphicOn f U) (hV : V ⊆ U) :
    (divisor f U).restrict hV = divisor f V := by
  ext x
  by_cases hx : x ∈ V
  · rw [Function.locallyFinsuppWithin.restrict_apply]
    simp [hf, hx, hf.mono_set hV, hV hx]
  · simp [hx]

/-- Adding an analytic function to a meromorphic one does not change the pole divisor. -/
theorem negPart_divisor_add_of_analyticNhdOn_right {f₁ f₂ : 𝕜 → E} (hf₁ : MeromorphicOn f₁ U)
    (hf₂ : AnalyticOnNhd 𝕜 f₂ U) :
    (divisor (f₁ + f₂) U)⁻ = (divisor f₁ U)⁻ := by
  ext x
  by_cases hx : x ∈ U
  · suffices -(meromorphicOrderAt (f₁ + f₂) x).untop₀ ⊔ 0 = -(meromorphicOrderAt f₁ x).untop₀ ⊔ 0 by
      simpa [negPart_def, hx, hf₁, hf₁.add hf₂.meromorphicOn]
    by_cases h : 0 ≤ meromorphicOrderAt f₁ x
    · suffices 0 ≤ meromorphicOrderAt (f₁ + f₂) x by simp_all
      calc 0
      _ ≤ min (meromorphicOrderAt f₁ x) (meromorphicOrderAt f₂ x) :=
        le_inf h (hf₂ x hx).meromorphicOrderAt_nonneg
      _ ≤ meromorphicOrderAt (f₁ + f₂) x :=
        meromorphicOrderAt_add (hf₁ x hx) (hf₂ x hx).meromorphicAt
    · suffices meromorphicOrderAt f₁ x < meromorphicOrderAt f₂ x by
        rwa [meromorphicOrderAt_add_eq_left_of_lt (hf₂.meromorphicOn x hx)]
      calc meromorphicOrderAt f₁ x
      _ < 0 := by simpa using h
      _ ≤ meromorphicOrderAt f₂ x := (hf₂ x hx).meromorphicOrderAt_nonneg
  simp [hx]

/-- Adding an analytic function to a meromorphic one does not change the pole divisor. -/
theorem negPart_divisor_add_of_analyticNhdOn_left {f₁ f₂ : 𝕜 → E} (hf₁ : AnalyticOnNhd 𝕜 f₁ U)
    (hf₂ : MeromorphicOn f₂ U) :
    (divisor (f₁ + f₂) U)⁻ = (divisor f₂ U)⁻ := by
  rw [add_comm]
  exact negPart_divisor_add_of_analyticNhdOn_right hf₂ hf₁

open WithTop in
/-- The divisor of the function `z ↦ z - z₀` at `x` is `0` if `x ≠ z₀`. -/
lemma divisor_sub_const_of_ne {U : Set 𝕜} {z₀ x : 𝕜} (hx : x ≠ z₀) : divisor (· - z₀) U x = 0 := by
  by_cases hu : x ∈ U
  · rw [divisor_apply (show MeromorphicOn (· - z₀) U by fun_prop) hu,
      ← untop₀_coe 0]
    congr
    exact (meromorphicOrderAt_eq_int_iff (by fun_prop)).mpr
      ⟨(· - z₀), analyticAt_id.fun_sub analyticAt_const, by simp [sub_ne_zero_of_ne hx]⟩
  · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu

/-- The divisor of the function `z ↦ z - z₀` at `z₀` is `1`. -/
lemma divisor_sub_const_self {z₀ : 𝕜} {U : Set 𝕜} (h : z₀ ∈ U) : divisor (· - z₀) U z₀ = 1 := by
  rw [divisor_apply (by fun_prop) h]
  simp

open scoped Pointwise

/-- Divisors are invariant under translation. -/
@[to_fun divisor_fun_comp_add_const_eq_divisor]
theorem divisor_comp_add_const_eq_divisor {c x : 𝕜} {f : 𝕜 → E} :
    divisor (f ∘ (· + c)) U (x - c) = divisor f (U + {c}) x := by
  by_cases h : ¬ MeromorphicOn f (U + {c})
  · have := meromorphicOn_comp_add_const_iff_meromorphicOn.not.2 h
    simp_all
  rw [not_not] at h
  have := meromorphicOn_comp_add_const_iff_meromorphicOn.2 h
  by_cases h₁ : ¬ x ∈ (U + {c})
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem,
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem]
    <;> simp_all [← sub_eq_add_neg]
  rw [divisor_apply, divisor_apply]
  <;> simp_all [← sub_eq_add_neg, meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]

/-- Divisors are invariant under translation. -/
@[to_fun divisor_fun_comp_sub_const_eq_divisor]
theorem divisor_comp_sub_const_eq_divisor {c : 𝕜} {f : 𝕜 → E} :
    divisor (f ∘ (· - c)) U (z + c) = divisor f (U - {c}) z := by
  rw [sub_eq_add_neg, Set.neg_singleton, ← divisor_comp_add_const_eq_divisor]
  simp_rw [← sub_eq_add_neg, sub_neg_eq_add]

/-- Divisors are invariant under translation, special case where the set is a ball.. -/
@[to_fun (attr := simp) divisor_ball_fun_comp_sub_const_eq_divisor_ball]
theorem divisor_ball_comp_sub_const_eq_divisor_ball {c : 𝕜} {R : ℝ} {f : 𝕜 → E} :
    divisor (f ∘ (· - c)) (ball c R) (z + c) = divisor f (ball 0 R) z := by
  rw [divisor_comp_sub_const_eq_divisor, ball_sub_singleton, sub_self]

/-- Divisors are invariant under translation, special case where the set is a closed ball. -/
@[to_fun (attr := simp) divisor_closedBall_fun_comp_sub_const_eq_divisor_closedBall]
theorem divisor_closedBall_comp_sub_const_eq_divisor_closedBall {c : 𝕜} {R : ℝ} {f : 𝕜 → E} :
    divisor (f ∘ (· - c)) (closedBall c R) (z + c) = divisor f (closedBall 0 R) z := by
  rw [divisor_comp_sub_const_eq_divisor, closedBall_sub_singleton, sub_self]

/-- Divisors are invariant under translation, special case where the set is a sphere. -/
@[to_fun (attr := simp) divisor_sphere_fun_comp_sub_const_eq_divisor_sphere]
theorem divisor_sphere_comp_sub_const_eq_divisor_sphere {c : 𝕜} {R : ℝ} {f : 𝕜 → E} :
    divisor (f ∘ (· - c)) (sphere c R) (z + c) = divisor f (sphere 0 R) z := by
  rw [divisor_comp_sub_const_eq_divisor, sphere_sub_singleton, sub_self]

/-!
## Pole Divisors of Polynomial Expressions
-/

open Finset in
/--
**Pole divisor of a polynomial expression**: the pole divisor of `Σ_{j≤d} a j * f ^ j` is bounded by
the sum of the pole divisors of the coefficients plus `d` times the pole divisor of `f`. Note the
factor `d` (and not `Σ_{j≤d} j`).
-/
theorem negPart_divisor_sum_mul_pow_le {f : 𝕜 → 𝕜} {a : ℕ → 𝕜 → 𝕜} {d : ℕ}
    (hf : MeromorphicOn f U) (ha : ∀ j ≤ d, MeromorphicOn (a j) U) :
    (divisor (∑ j ∈ range (d + 1), a j * f ^ j) U)⁻
      ≤ ∑ j ∈ range (d + 1), (divisor (a j) U)⁻ + d • (divisor f U)⁻ := by
  have ha' (j) (hj : j ∈ range (d + 1)) : MeromorphicOn (a j) U := ha j (mem_range_succ_iff.mp hj)
  refine negPart_divisor_sum_le (by positivity)
    (fun j hj ↦ (ha' j hj).mul (hf.pow j)) fun j hj ↦ ?_
  calc
    (divisor (a j * f ^ j) U)⁻
    _ ≤ (divisor (a j) U)⁻ + (divisor (f ^ j) U)⁻ := negPart_divisor_mul_le (ha' j hj) (hf.pow j)
    _ = (divisor (a j) U)⁻ + j • (divisor f U)⁻ := by simp [divisor_pow hf]
    _ ≤ ∑ j ∈ range (d + 1), (divisor (a j) U)⁻ + d • (divisor f U)⁻ := by
      gcongr
      · exact single_le_sum (f := fun j ↦ (divisor (a j) U)⁻) (fun _ _ ↦ by positivity) hj
      · grind

open Finset in
/--
**Pole divisor of a monic polynomial in `f`**: `d` times the pole divisor of `f` is bounded by the
pole divisor of `f ^ d + Σ_{j<d} a j * f ^ j` plus `d` times the sum of the pole divisors of the
coefficients.

The proof writes `f ^ d` as the difference of the monic expression and its lower-order part
`Σ_{j<d} a j * f ^ j`, whose pole divisor is controlled by `negPart_divisor_sum_mul_pow_le`. At
every point, the pole order of `f ^ d` is therefore bounded either by the pole order of the monic
expression, or by the pole order of the lower-order part; in the latter case, the pole order of `f`
is bounded by the sum of the pole orders of the coefficients.
-/
theorem nsmul_negPart_divisor_le_of_monic_eq {f : 𝕜 → 𝕜} {a : ℕ → 𝕜 → 𝕜} {d : ℕ}
    (hf : MeromorphicOn f U) (ha : ∀ j < d, MeromorphicOn (a j) U) :
    d • (divisor f U)⁻
      ≤ (divisor (f ^ d + ∑ j ∈ range d, a j * f ^ j) U)⁻
        + d • ∑ j ∈ range d, (divisor (a j) U)⁻ := by
  cases d with | zero => simp | succ d =>
  set g := ∑ j ∈ range (d + 1), a j * f ^ j
  have hg : MeromorphicOn g U := .sum fun j hj ↦ (ha j (by grind)).mul (hf.pow j)
  have key := calc
    (d + 1) • (divisor f U)⁻
    _ = (divisor (f ^ (d + 1) + g + (-1 : 𝕜) • g) U)⁻ := by simp [divisor_pow hf]
    _ ≤ max (divisor (f ^ (d + 1) + g) U)⁻ (divisor ((-1 : 𝕜) • g) U)⁻ :=
      negPart_divisor_add_le_max (by fun_prop) (by fun_prop)
    _ ≤ max (divisor (f ^ (d + 1) + g) U)⁻
        (∑ j ∈ range (d + 1), (divisor (a j) U)⁻ + d • (divisor f U)⁻) := by
      gcongr
      rw [divisor_const_smul (by simp)]
      exact negPart_divisor_sum_mul_pow_le hf fun j hj ↦ ha j (by grind)
  intro z
  suffices (d + 1) • (divisor f U z)⁻ ≤ (divisor (f ^ (d + 1) + g) U z)⁻ +
      (d + 1) • ∑ j ∈ range (d + 1), (divisor (a j) U z)⁻ by simpa
  obtain hz | hz : (d + 1) • (divisor f U z)⁻ ≤ (divisor (f ^ (d + 1) + g) U z)⁻ ∨
      (divisor f U z)⁻ ≤ ∑ j ∈ range (d + 1), (divisor (a j) U z)⁻ := by
    simpa [succ_nsmul', one_add_mul, add_comm (d : ℤ)] using key z
  · exact le_add_of_le_of_nonneg hz (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (by gcongr)

/-!
## Divisor of the Derivative
-/

/--
Pole divisor of the derivative: the poles of `deriv f` are exactly the poles of `f`, with
multiplicity increased by exactly one.
-/
theorem negPart_divisor_deriv [CompleteSpace E] [CharZero 𝕜] {f : 𝕜 → E}
    (hf : MeromorphicOn f U) :
    (divisor (deriv f) U)⁻ = (divisor f U)⁻ + ((divisor f U)⁻).truncate₁ := by
  ext z
  by_cases hz : z ∈ U
  · simp only [locallyFinsuppWithin.negPart_apply, locallyFinsuppWithin.coe_add, Pi.add_apply,
      locallyFinsuppWithin.truncate_apply, divisor_apply hf hz, divisor_apply hf.deriv hz]
    obtain h | h := le_or_gt 0 (meromorphicOrderAt f z)
    · -- No pole of `f` at `z`, hence no pole of `deriv f`.
      have h' := meromorphicOrderAt_deriv_nonneg (hf z hz) h
      simp [negPart_eq_zero.2 (WithTop.untop₀_nonneg.2 h),
        negPart_eq_zero.2 (WithTop.untop₀_nonneg.2 h')]
    · -- Pole of order `-n` at `z`: there, `deriv f` has a pole of order `-n + 1`.
      lift meromorphicOrderAt f z to ℤ using h.ne_top with n hn
      have hn₀ : n < 0 := mod_cast h
      rw [meromorphicOrderAt_deriv_eq_sub_one (mod_cast hn₀.ne) hn.symm]
      simp only [WithTop.untop₀_coe, negPart_def]
      omega
  · simp [hz]

/--
Pole divisor of the iterated derivative: the poles of `deriv^[k] f` are exactly the poles of `f`,
with multiplicity increased by exactly `k`.
-/
theorem negPart_divisor_iterate_deriv [CompleteSpace E] [CharZero 𝕜] {f : 𝕜 → E}
    (hf : MeromorphicOn f U) (k : ℕ) :
    (divisor (deriv^[k] f) U)⁻ = (divisor f U)⁻ + k • ((divisor f U)⁻).truncate₁ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', negPart_divisor_deriv hf.iterated_deriv, ih,
      locallyFinsuppWithin.truncate_add_nsmul_truncate (by positivity), succ_nsmul, add_assoc]

/--
Iterated differentiation does not change the set of poles: the truncated pole divisors of
`deriv^[k] f` and of `f` agree.
-/
theorem truncate_negPart_divisor_iterate_deriv [CompleteSpace E] [CharZero 𝕜] {f : 𝕜 → E}
    (hf : MeromorphicOn f U) (k : ℕ) :
    ((divisor (deriv^[k] f) U)⁻).truncate₁ = ((divisor f U)⁻).truncate₁ := by
  rw [negPart_divisor_iterate_deriv hf,
    locallyFinsuppWithin.truncate_add_nsmul_truncate (by positivity)]

/--
Differentiation does not change the set of poles: the truncated pole divisors of `deriv f` and of
`f` agree.
-/
theorem truncate_negPart_divisor_deriv [CompleteSpace E] [CharZero 𝕜] {f : 𝕜 → E}
    (hf : MeromorphicOn f U) :
    ((divisor (deriv f) U)⁻).truncate₁ = ((divisor f U)⁻).truncate₁ :=
  truncate_negPart_divisor_iterate_deriv hf 1

/--
Zero divisor of the derivative, pointwise: away from the points where `f - a` has order zero, the
zero divisor of `deriv f` is obtained from the zero divisor of `f - a` by decreasing every positive
multiplicity by one. In particular, an `a`-point of `f` of multiplicity `m` is a zero of `deriv f`
of multiplicity `m - 1`.
-/
theorem posPart_divisor_sub_truncate_apply_eq_divisor_deriv [CompleteSpace E] [CharZero 𝕜]
    {f : 𝕜 → E} {a : E} (hf : MeromorphicOn f U) (h : meromorphicOrderAt (f · - a) z ≠ 0) :
    ((divisor (f · - a) U)⁺ - ((divisor (f · - a) U)⁺).truncate₁) z = (divisor (deriv f) U)⁺ z := by
  by_cases hz : z ∈ U
  · simp only [locallyFinsuppWithin.coe_sub, Pi.sub_apply, locallyFinsuppWithin.posPart_apply,
      locallyFinsuppWithin.truncate_apply, divisor_apply hf.deriv hz,
      divisor_apply (show MeromorphicOn (f · - a) U by fun_prop) hz]
    rw [← deriv_sub_const_fun (f := f) a]
    cases hn : meromorphicOrderAt (f · - a) z with
    | top =>
      -- `f` is locally constant around `z`: both sides vanish.
      rw [meromorphicOrderAt_deriv_eq_top hn]
      simp
    | coe n =>
      -- Order `n ≠ 0` at `z`: there, `deriv f` has order `n - 1`.
      have hn₀ : n ≠ 0 := by simpa [hn] using h
      rw [meromorphicOrderAt_deriv_eq_sub_one (mod_cast hn₀) hn]
      simp only [WithTop.untop₀_coe, posPart_def]
      omega
  · simp [hz]

/--
Zero divisor of the derivative, one target: an `a`-point of `f` of multiplicity `m` is a zero of
`deriv f` of multiplicity `m - 1`.

In contrast to `negPart_divisor_deriv`, this statement involves a target value `a`. Neither the
poles of `f - a` nor the derivative `deriv f` depend on `a`, but the zeros of `f - a` do. The zero
divisor of `deriv f` therefore bounds the multiple `a`-points of `f` for every single value `a`. See
`sum_posPart_divisor_sub_truncate_le_divisor_deriv` for a version that takes finitely many values
into account simultaneously.

The inequality is strict in general: for `b ≠ a`, every `b`-point of `f` of multiplicity at least
two is a zero of `deriv f` that does not contribute to the left-hand side. These are the only points
where the two sides differ, see `posPart_divisor_sub_truncate_apply_eq_divisor_deriv`.
-/
theorem posPart_divisor_sub_truncate_le_divisor_deriv [CompleteSpace E] [CharZero 𝕜]
    {f : 𝕜 → E} {a : E} (hf : MeromorphicOn f U) :
    (divisor (f · - a) U)⁺ - ((divisor (f · - a) U)⁺).truncate₁ ≤ (divisor (deriv f) U)⁺ := by
  rw [locallyFinsuppWithin.le_def]
  intro z
  by_cases h : meromorphicOrderAt (f · - a) z = 0
  · -- Order zero at `z`: the left-hand side vanishes.
    have : divisor (f · - a) U z = 0 := by
      by_cases hz : z ∈ U
      · simp [divisor_apply (show MeromorphicOn (f · - a) U by fun_prop) hz, h]
      · simp [hz]
    simp [this, posPart_nonneg]
  · exact (posPart_divisor_sub_truncate_apply_eq_divisor_deriv hf h).le

/--
Zero divisor of the derivative, several targets: multiple `a`-points of `f`, for `a` in a finite set
`s`, are zeros of `deriv f`, since at most one target is attained at any given point.
-/
theorem sum_posPart_divisor_sub_truncate_le_divisor_deriv [CompleteSpace E] [CharZero 𝕜]
    {f : 𝕜 → E} (hf : MeromorphicOn f U) (s : Finset E) :
    ∑ a ∈ s, ((divisor (f · - a) U)⁺ - ((divisor (f · - a) U)⁺).truncate₁) ≤
      (divisor (deriv f) U)⁺ := by
  rw [locallyFinsuppWithin.le_def]
  intro z
  simp only [locallyFinsuppWithin.coe_sum, Finset.sum_apply]
  -- Targets `a` that are not attained at `z` do not contribute to the sum.
  have hzero (a : E) (ha : meromorphicOrderAt (f · - a) z ≤ 0) :
      ((divisor (f · - a) U)⁺ - ((divisor (f · - a) U)⁺).truncate₁) z = 0 := by
    have : divisor (f · - a) U z ≤ 0 := by
      by_cases hz : z ∈ U
      · rw [divisor_apply (by fun_prop) hz]
        simpa using WithTop.untop₀_le_untop₀ (by simp) ha
      · simp [hz]
    simp [posPart_eq_zero.2 this]
  by_cases! H : ∃ a₀ ∈ s, 0 < meromorphicOrderAt (f · - a₀) z
  · -- At most one target `a₀` is attained at `z`.
    obtain ⟨a₀, ha₀s, ha₀⟩ := H
    rw [Finset.sum_eq_single_of_mem a₀ ha₀s fun b _ hb ↦
      hzero b (meromorphicOrderAt_sub_const_eq_zero_of_ne hb ha₀).le]
    exact locallyFinsuppWithin.le_def.1 (posPart_divisor_sub_truncate_le_divisor_deriv hf) z
  · exact (Finset.sum_eq_zero fun a ha ↦ hzero a (H a ha)).trans_le (by simp [posPart_nonneg])

end MeromorphicOn
