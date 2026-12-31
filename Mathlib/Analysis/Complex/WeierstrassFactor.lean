/-
Copyright (c) 2027 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Weierstrass factorization theorem

We start by defining the elementary factor `Complex.weierstrassFactor p z`, which is an entire
function with a simple zero at `z = 1`, with flatness of order `p` at `z = 0`. The *Weierstrass
product theorem* says that given a suitable sequence of nonzero complex numbers `a : ι → ℂ` and
their associated `p : ι → ℕ`, there is always an entire function `Complex.weierstrassProduct` with
zeros exactly at all `a` with multiplicity counted, which is the product of
`Complex.weierstrassFactor (p i) (z / a i)`. The condition for this to hold is
`Complex.IsWeierstrassAdmissible`.

The *Weierstrass factorization theorem* says an entire function `f` that is not constantly zero can
always be factorized according to its zeros:
`f z = z ^ m * Complex.exp (g z) * Complex.weierstrassProduct a p z`, where `m` is the analytic
order of `f` at `z = 0`, `g` is another entire function, and `a` are the nonzero zeros of `f`
repeated according to multiplicity.

## Main declarations
* `Complex.weierstrassFactor`: the elementary factor.
* `Complex.weierstrassProduct`: the product of elementary factors.
* `Complex.IsWeierstrassAdmissible`: the condition that makes `Complex.weierstrassProduct`
  well-defined.

TODO: this file currently only has the Weierstrass product theorem. Prove the Weierstrass
factorization theorem.
-/

public section

open Filter

namespace Complex

/--
The elementary factor $`E_p(z) = (1 - z) \exp (\sum_{n = 1}^p z^n / n)`, an analytic function with
a simple zero at `z = 1` and flatness of order `p` at `z = 0`.
-/
@[expose]
noncomputable def weierstrassFactor (p : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (-logTaylor (p + 1) (-z))

local notation "E" => weierstrassFactor

@[simp]
theorem weierstrassFactor_zero (p : ℕ) : E p 0 = 1 := by
  simp [weierstrassFactor, logTaylor_at_zero]

@[simp]
theorem weierstrassFactor_one (p : ℕ) : E p 1 = 0 := by
  simp [weierstrassFactor]

@[simp]
theorem weierstrassFactor_eq_zero_iff (p : ℕ) {z : ℂ} : E p z = 0 ↔ z = 1 := by
  simp [weierstrassFactor, sub_eq_zero, Eq.comm (a := z)]

@[fun_prop]
theorem analyticAt_weierstrassFactor (p : ℕ) (z : ℂ) : AnalyticAt ℂ (E p) z := by
  unfold weierstrassFactor
  fun_prop

@[fun_prop]
theorem analyticOnNhd_weierstrassFactor (p : ℕ) : AnalyticOnNhd ℂ (E p) .univ :=
  fun z _ ↦ analyticAt_weierstrassFactor p z

@[simp]
theorem analyticOrderAt_weierstrassFactor_one (p : ℕ) : analyticOrderAt (E p) 1 = 1 := by
  unfold weierstrassFactor
  rw [analyticOrderAt_fun_mul (by fun_prop) (by fun_prop), analyticOrderAt_const_sub_id_self,
    (AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)).mpr (by exact exp_ne_zero _), add_zero]

/--
A bound showing that `weierstrassFactor p z - 1` has vanishing order of `p + 1`.

TODO: this can be strengthened to `‖weierstrassFactor p z - 1‖ ≤ ‖z‖ ^ (p + 1)` for `‖z‖ ≤ 1`
-/
theorem norm_weierstrassFactor_sub_one_le (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2⁻¹) :
    ‖weierstrassFactor p z - 1‖ ≤ 4 * ‖z‖ ^ (p + 1) := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have h : ‖log (1 - z) - logTaylor (p + 1) (-z)‖ ≤ 2 * ‖z‖ ^ (p + 1) := by
    grw [sub_eq_add_neg 1, norm_log_sub_logTaylor_le _ (by simpa using hz1), norm_neg, mul_comm, hz]
    norm_num
    exact div_le_self (by simp) (by simp)
  calc
    _ = ‖exp (log (1 - z) - logTaylor (p + 1) (-z)) - 1‖ := by
      grind [weierstrassFactor, sub_eq_add_neg, exp_add, exp_log, norm_one, sub_eq_zero]
    _ ≤ 2 * ‖log (1 - z) - logTaylor (p + 1) (-z)‖ := by
      apply Complex.norm_exp_sub_one_le
      grw [h, hz, pow_add, pow_one, mul_comm 2, inv_mul_cancel_right₀ (by simp)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    _ ≤ 4 * ‖z‖ ^ (p + 1) := by
      grind

variable {ι : Type*} {a : ι → ℂ} {p : ι → ℕ}

variable (a p) in
/-- The condition to make a well-defined Weierstrass product for a sequence of zeros `a` and
associated `p`: `(r / ‖a i‖) ^ (p i + 1)` is summable for any positive `r`. The generic index type
covers both finite cases and infinite cases. In the literature, infinite cases are often written
with `ℕ` as the index type. -/
@[expose]
def IsWeierstrassAdmissible : Prop :=
  ∀ r : ℝ, 0 < r → Summable fun i ↦ (r / ‖a i‖) ^ (p i + 1)

variable (a p) in
theorem IsWeierstrassAdmissible.of_finite [Finite ι] :
    IsWeierstrassAdmissible a p :=
  fun _ _ ↦ Summable.of_finite

@[to_fun]
theorem IsWeierstrassAdmissible.comp (h : IsWeierstrassAdmissible a p) {α : Type*} {f : α → ι}
    (hf : Function.Injective f) :
    IsWeierstrassAdmissible (a ∘ f) (p ∘ f) :=
  fun r hr ↦ (h r hr).comp_injective hf

@[to_fun]
theorem IsWeierstrassAdmissible.subtype (h : IsWeierstrassAdmissible a p) (pred : ι → Prop) :
    IsWeierstrassAdmissible (a ∘ (↑) : {i // pred i} → ℂ) (p ∘ (↑)) :=
  h.comp Subtype.val_injective

/-- `Complex.IsWeierstrassAdmissible a p` implies finitely many nonzero `a i` appears within a
given radius. -/
theorem IsWeierstrassAdmissible.eventually_le_norm_or_eq_zero (h : IsWeierstrassAdmissible a p)
    (r : ℝ) :
    ∀ᶠ i in cofinite, r ≤ ‖a i‖ ∨ a i = 0 := by
  by_cases! hr : r ≤ 0
  · exact .of_forall fun x ↦ Or.inl <| hr.trans (norm_nonneg _)
  filter_upwards
    [NormedAddGroup.tendsto_nhds_zero.mp (h r hr).tendsto_cofinite_zero 1 zero_lt_one] with i
  rw [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (by simp), norm_div, norm_norm,
    Real.norm_of_nonneg hr.le]
  by_cases h : a i = 0
  · simp [h]
  · exact fun h' ↦ Or.inl ((div_lt_one₀ (by simpa using h)).mp h').le

theorem IsWeierstrassAdmissible.mono {q : ι → ℕ} (h : IsWeierstrassAdmissible a p)
    (hq : p ≤ᶠ[cofinite] q) :
    IsWeierstrassAdmissible a q := by
  intro r hr
  apply (h r hr).of_norm_bounded_eventually
  filter_upwards [h.eventually_le_norm_or_eq_zero r, hq] with i h hq
  rcases h with h | h
  · rw [norm_pow, norm_div, norm_norm, Real.norm_of_nonneg hr.le]
    apply pow_right_anti₀ (by positivity) ((div_le_one₀ (hr.trans_le h)).mpr h)
    simpa using hq
  · simp [h]

theorem IsWeierstrassAdmissible.of_tendsto_cofinite_atTop_of_injecive
    (ha : Tendsto (‖a ·‖) cofinite atTop) (hp : Function.Injective p) :
    IsWeierstrassAdmissible a p := by
  intro r hr
  have : Summable fun i ↦ (1 / 2 : ℝ) ^ (p i + 1) :=
    summable_geometric_two.comp_injective ((add_left_injective 1).comp hp)
  refine .of_norm_bounded_eventually this ?_
  filter_upwards [ha.eventually_ge_atTop (2 * r)] with i hi
  grw [Real.norm_of_nonneg (by positivity), ← hi, div_mul_cancel_right₀ hr.ne.symm, inv_eq_one_div]

/-- `Complex.IsWeierstrassAdmissible a p` implies a nonzero value appears in `a` finitely many
times. -/
theorem IsWeierstrassAdmissible.finite_preimage_of_ne_zero (h : IsWeierstrassAdmissible a p) {z : ℂ}
    (hz : z ≠ 0) :
    (a ⁻¹' {z}).Finite :=
  (eventually_cofinite.mpr (h.eventually_le_norm_or_eq_zero (‖z‖ + 1))).subset (by grind)

/-- `Complex.IsWeierstrassAdmissible a p` implies `a` tends to infinity along the cofinite filter,
provided that all its terms are nonzero. -/
theorem IsWeierstrassAdmissible.tendsto_norm_atTop (h : IsWeierstrassAdmissible a p)
    (ha : ∀ i, a i ≠ 0) :
    Tendsto (‖a ·‖) cofinite atTop := by
  refine Filter.tendsto_atTop.mpr fun r ↦ ?_
  filter_upwards [h.eventually_le_norm_or_eq_zero r] with i
  simp [ha i]

/-- Conversely, if a sequence `a` tends to infinity, there exists an associated `p` such
that `Complex.IsWeierstrassAdmissible a p`. This is part of the *Weierstrass product theorem*: the
existence of `p` can be derived from zeros alone. -/
theorem exists_isWeierstrassAdmissible_of_tendsto_cofinite_atTop
    (ha : Tendsto (‖a ·‖) cofinite atTop) :
    ∃ p, IsWeierstrassAdmissible a p := by
  have := countable_of_tendsto_cofinite_atTop ha
  obtain ⟨p, hp⟩ := exists_injective_nat ι
  exact ⟨p, .of_tendsto_cofinite_atTop_of_injecive ha hp⟩

variable (a p) in
/-- An elementary bound used for uniform multipliability of `Complex.weierstrassFactor`. -/
private noncomputable def bound (x : ℂ) (i : ι) : ℝ :=
  4 * ((‖x‖ + 1) / ‖a i‖) ^ (p i + 1)

private theorem IsWeierstrassAdmissible.summable_bound (h : IsWeierstrassAdmissible a p) (x : ℂ) :
    Summable (bound a p x) :=
  (h _ (by positivity)).mul_left 4

private theorem IsWeierstrassAdmissible.eventually_norm_weierstrassFactor_sub_one_le
    (h : IsWeierstrassAdmissible a p) (x : ℂ) :
    ∀ᶠ (i : ι) in cofinite,
      ∀ z ∈ Metric.closedBall x 1, ‖weierstrassFactor (p i) (z / a i) - 1‖ ≤ bound a p x i := by
  filter_upwards [h.eventually_le_norm_or_eq_zero (2 * (‖x‖ + 1))] with i hx z hz
  rcases hx with hx | hx
  · rw [Metric.mem_closedBall] at hz
    have hz : ‖z / a i‖ ≤ (‖x‖ + 1) / ‖a i‖ := by
      grw [norm_div, ← hz, dist_eq_norm_sub, ← norm_add_le, add_sub_cancel]
    grw [norm_weierstrassFactor_sub_one_le _ ?_, hz, bound]
    grw [hz, ← hx, div_mul_cancel_right₀ (by positivity)]
  · simp [hx, bound]

/-- `Complex.IsWeierstrassAdmissible` implies local uniform multipliability of
`Complex.weierstrassFactor`. -/
theorem IsWeierstrassAdmissible.multipliableLocallyUniformly_weierstrassFactor
    (h : IsWeierstrassAdmissible a p) :
    MultipliableLocallyUniformly fun i z ↦ E (p i) (z / a i) := by
  refine multipliableLocallyUniformly_of_of_forall_exists_nhds
    fun x ↦ ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds _ zero_lt_one, ?_⟩
  simpa using (h.summable_bound x).multipliableUniformlyOn_one_add (isCompact_closedBall x 1)
    (h.eventually_norm_weierstrassFactor_sub_one_le x) (fun i z hz ↦ by fun_prop)

theorem IsWeierstrassAdmissible.multipliable_weierstrassFactor (h : IsWeierstrassAdmissible a p)
    (z : ℂ) :
    Multipliable fun i ↦ E (p i) (z / a i) :=
  h.multipliableLocallyUniformly_weierstrassFactor.multipliable

variable (a p) in
/-- The Weierstrass product, defined as the product of `Complex.weierstrassFactor (p i) (z / a i)`.

If `a i = 0` for some `i`, they contribute junk factors 1.
-/
@[expose]
noncomputable def weierstrassProduct (z : ℂ) : ℂ :=
  ∏' i, E (p i) (z / a i)

local notation "P" => weierstrassProduct

variable (a p) in
@[simp]
theorem weierstrassProduct_zero : P a p 0 = 1 := by
  simp [weierstrassProduct]

variable (p) in
theorem weierstrassProduct_eq_zero {i : ι} (h : a i ≠ 0) :
    P a p (a i) = 0 :=
  tprod_of_exists_eq_zero ⟨i, by simp [h]⟩

theorem IsWeierstrassAdmissible.hasProdLocallyUniformly_weierstrassFactor
    (h : IsWeierstrassAdmissible a p) :
    HasProdLocallyUniformly (fun i z ↦ E (p i) (z / a i)) (P a p) :=
  h.multipliableLocallyUniformly_weierstrassFactor.hasProdLocallyUniformly

theorem IsWeierstrassAdmissible.hasProd_weierstrassFactor (h : IsWeierstrassAdmissible a p)
    (z : ℂ) :
    HasProd (fun i ↦ E (p i) (z / a i)) (P a p z) :=
  h.hasProdLocallyUniformly_weierstrassFactor.hasProd

theorem IsWeierstrassAdmissible.analyticOn_weierstrassProduct (h : IsWeierstrassAdmissible a p) :
    AnalyticOn ℂ (P a p) .univ := by
  rw [Complex.analyticOn_iff_differentiableOn isOpen_univ]
  exact h.hasProdLocallyUniformly_weierstrassFactor.tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ _ _ ↦ by fun_prop) isOpen_univ

/-- *Weierstrass product theorem*: `Complex.weierstrassProduct a p` is an entire function. -/
@[fun_prop]
theorem IsWeierstrassAdmissible.analyticAt_weierstrassProduct (h : IsWeierstrassAdmissible a p)
    (z : ℂ) :
    AnalyticAt ℂ (P a p) z :=
  h.analyticOn_weierstrassProduct.analyticAt univ_mem

/-- *Weierstrass product theorem*: `Complex.weierstrassProduct a p` is an entire function. -/
@[fun_prop]
theorem IsWeierstrassAdmissible.analyticOnNhd_weierstrassProduct (h : IsWeierstrassAdmissible a p) :
    AnalyticOnNhd ℂ (P a p) .univ :=
  fun z _ ↦ h.analyticAt_weierstrassProduct z

/-- If indices are partitioned into two sets, `Complex.weierstrassProduct` factorizes accordingly.
-/
@[to_fun]
theorem IsWeierstrassAdmissible.weierstrassProduct_mul_weierstrassProduct_compl
    (h : IsWeierstrassAdmissible a p) (s : Set ι) :
    P (a ∘ (↑) : s → ℂ) (p ∘ (↑)) * P (a ∘ (↑) : ↥sᶜ → ℂ) (p ∘ (↑)) = P a p := by
  ext z
  have h₁ : Multipliable ((fun i ↦ E (p i) (z / a i)) ∘ (↑) : s → ℂ) :=
    (h.subtype _).multipliable_weierstrassFactor z
  have h₂ : Multipliable ((fun i ↦ E (p i) (z / a i)) ∘ (↑) : ↥sᶜ → ℂ) :=
    (h.subtype _).multipliable_weierstrassFactor z
  exact Multipliable.tprod_mul_tprod_compl h₁ h₂

/-- *Weierstrass product theorem*: `Complex.weierstrassProduct a p` has zeros exactly at nonzero
`a`. -/
theorem IsWeierstrassAdmissible.weierstrassProduct_eq_zero_iff (h : IsWeierstrassAdmissible a p)
    {z : ℂ} :
    P a p z = 0 ↔ z ∈ Set.range a ∧ z ≠ 0 where
  mp heq0 := by
    contrapose! +distrib heq0 with hz
    rcases hz with hz | hz
    on_goal 2 => simp [hz]
    rw [Set.mem_range, not_exists] at hz
    convert_to ∏' i, (1 + (E (p i) (z / a i) - 1)) ≠ 0
    · simp [weierstrassProduct]
    refine tprod_one_add_ne_zero_of_summable (fun i ↦ by grind [weierstrassFactor_eq_zero_iff]) ?_
    apply (h.summable_bound z).of_norm_bounded_eventually
    filter_upwards [h.eventually_norm_weierstrassFactor_sub_one_le z] with i h
    simpa using h z
  mpr h := by
    obtain ⟨⟨i, rfl⟩, hz⟩ := h
    exact weierstrassProduct_eq_zero p hz

/-- *Weierstrass product theorem*: `Complex.weierstrassProduct a p` has vanishing order at nonzero
`z` equal to the number of times `z` appears in the sequence `a`. -/
theorem IsWeierstrassAdmissible.analyticOrderAt_weierstrassProduct (h : IsWeierstrassAdmissible a p)
    {z : ℂ} (hz : z ≠ 0) :
    analyticOrderAt (P a p) z = Set.encard (a ⁻¹' {z}) := by
  let s := (h.finite_preimage_of_ne_zero hz).toFinset
  have h₁ : AnalyticAt ℂ (P (a ∘ (↑) : ↥(s : Set ι) → ℂ) (p ∘ (↑))) z :=
    (h.subtype _).analyticAt_weierstrassProduct z
  have h₂ : AnalyticAt ℂ (P (a ∘ (↑) : ↥(s : Set ι)ᶜ → ℂ) (p ∘ (↑))) z :=
    (h.subtype _).analyticAt_weierstrassProduct z
  calc
    _ = ∑ i ∈ s, analyticOrderAt (fun z ↦ E (p i) (z / a i)) z +
        analyticOrderAt (P (a ∘ (↑) : ↥(s : Set ι)ᶜ → ℂ) (p ∘ (↑))) z := by
      rw [← Finset.analyticOrderAt_fun_prod fun _ _ ↦ by fun_prop,
        ← h.weierstrassProduct_mul_weierstrassProduct_compl s, analyticOrderAt_mul h₁ h₂]
      congr with z
      rw [weierstrassProduct, ← Finset.tprod_subtype]
      simp
    _ = ∑ i ∈ s, 1 + 0 := by
      congrm $(Finset.sum_congr rfl fun i hi ↦ ?_) + ?_
      · obtain rfl : a i = z := by simpa [s] using hi
        suffices analyticOrderAt (E (p i) ∘ fun x ↦ x / a i) (a i) = 1 by simpa
        rw [analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simpa using hz), div_self hz,
          analyticOrderAt_weierstrassFactor_one]
      · rw [h₂.analyticOrderAt_eq_zero, ne_eq, (h.subtype _).weierstrassProduct_eq_zero_iff]
        aesop
    _ = Set.encard (a ⁻¹' {z}) := by
      simp [← Set.encard_coe_eq_coe_finsetCard, s]

theorem IsWeierstrassAdmissible.analyticOrderNatAt_weierstrassProduct
    (h : IsWeierstrassAdmissible a p) {z : ℂ} (hz : z ≠ 0) :
    analyticOrderNatAt (P a p) z = Set.ncard (a ⁻¹' {z}) := by
  rw [analyticOrderNatAt, h.analyticOrderAt_weierstrassProduct hz, Set.ncard]

end Complex
