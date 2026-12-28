/-
Copyright (c) 2021 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.MeasureTheory.Covering.VitaliFamily
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.LEWithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Order.CountableSeparating

/-!
# Differentiation of measures

On a topological space with a measure `μ`, consider a Vitali filter family
(i.e., for each `x` one has a filter on the sets shrinking to `x`,
with a good behavior with respect to covering theorems, see `VitaliFilterFamily`).
Consider also another measure `ρ`. Then, for almost every `x`, the ratio `ρ a / μ a` converges when
`a` shrinks to `x` along the Vitali filter family, towards the Radon-Nikodym derivative of `ρ` with
respect to `μ`. This is the main theorem on differentiation of measures.

This theorem is proved in this file, under the name `VitaliFilterFamily.ae_tendsto_rnDeriv`.
We assume that both measures are σ-finite and outer regular.
E.g., this is true for locally finite measures on a second countable metric space.
Note that, almost surely, `μ a` is eventually positive and finite (see
`VitaliFilterFamily.ae_eventually_measure_pos` and `VitaliFilterFamily.eventually_measure_lt_top`),
so the ratio really makes sense.

We also restate all these theorems for a `VitaliFamily`
on a second countable (pseudo)metric space, see, e.g., `VitaliFamily.ae_tendsto_rnDeriv`.
For concrete applications, one needs concrete instances of Vitali families, as provided for instance
by `Besicovitch.vitaliFamily` (for balls) or by `Vitali.vitaliFamily` (for doubling measures).

Specific applications to Lebesgue density points and the Lebesgue differentiation theorem are also
derived:

* `VitaliFilterFamily.ae_tendsto_measure_inter_div` states that, for almost every point `x ∈ s`,
  then `μ (s ∩ a) / μ a` tends to `1` as `a` shrinks to `x` along a Vitali family.
* `VitaliFilterFamily.ae_tendsto_average_norm_sub` states that, for almost every point `x`, then the
  average of `y ↦ ‖f y - f x‖` on `a` tends to `0` as `a` shrinks to `x` along a Vitali family.

## Outer measures

If `ρ` is an _outer measure_, then we prove some useful upper estimates on `ρ s`
in terms of `v.liminfRatio ρ x` defined as the lower limit of `ρ a / μ a` along `v.filterAt x`.

Namely, let `ρ` be an outer measure that vanishes on `μ`-null sets.

: `VitaliFilterFamily.outerMeasure_le_of_frequently_le`

  If `ρ a ≤ ν a` frequently along `v.filterAt x` for all `x ∈ s`, where `ν` is another measure,
  then `ρ s ≤ ν s`.

: `VitaliFilterFamily.outerMeasure_le_lintegral_liminfRatio`

  `ρ s ≤ ∫⁻ x in s, v.liminfRatio ρ x ∂μ` for any set `s`.

  Note that in this case `v.liminfRatio ρ` is not guaranteed to be a.e.-measurable,
  and right hand side is the lower Lebesgue integral.

## Sketch of proof

Let `v` be a Vitali filter family for `μ`.
First, assume that `ρ` is an outer measure that is absolutely continuous with respect to `μ`.

Let `f x = v.liminfRatio ρ x` be the lower limit of `ρ a / μ a` along `v.filterAt x`.

Assume for simplicity that `ρ` is absolutely continuous with
respect to `μ`, as the case of a singular measure is easier.

It is easy to see that a set `s` on which `liminf ρ a / μ a < q` satisfies `ρ s ≤ q * μ s`, by using
a disjoint subcovering provided by the definition of Vitali families. Similarly, a set on which
`q < limsup ρ a / μ a` satisfies `q * μ s ≤ ρ s`. Let `f = ρ.rnDeriv μ`, so that
`ρ s = ∫⁻ x in s, f x ∂μ` for measurable sets `s`.

* Slicing `s` along the values of a measurable minorant of `v.liminfRatio ρ` and using the first
  estimate gives `ρ s ≤ ∫⁻ x in s, v.liminfRatio ρ x ∂μ`, hence `f ≤ v.liminfRatio ρ` almost
  everywhere. This part works for outer measures `ρ` vanishing on `μ`-null sets, see
  `VitaliFilterFamily.outerMeasure_le_lintegral_liminfRatio`.
* On a set `s` where `f < q < limsup ρ a / μ a`, the second estimate gives
  `q * μ s ≤ ρ s = ∫⁻ x in s, f x ∂μ`, which forces `μ s = 0`. Hence `limsup ρ a / μ a ≤ f`
  almost everywhere.

Together, these show that `ρ a / μ a` tends to `f x` for almost every `x`. Finally, the singular
part of `ρ` is handled separately, see `VitaliFilterFamily.ae_eventually_measure_zero_of_singular`.

## Counterexample

For a `VitaliFamily`, we assume that the space is second countable. Without this assumption,
measures may be zero locally but nonzero globally, which is not compatible with differentiation
theory (which deduces global information from local one). Here is an example displaying this
behavior.

Define a measure `μ` by `μ s = 0` if `s` is covered by countably many balls of radius `1`,
and `μ s = ∞` otherwise. This is indeed a countably additive measure, which is moreover
locally finite and doubling at small scales. It vanishes on every ball of radius `1`, so all the
quantities in differentiation theory (defined as ratios of measures as the radius tends to zero)
make no sense. However, the measure is not globally zero if the space is big enough.

## References

* {cite "Federer1996"}[Herbert Federer, Geometric Measure Theory, Chapter 2.9]
-/

@[expose] public section

open MeasureTheory Metric Set Filter TopologicalSpace MeasureTheory.Measure

open scoped Filter ENNReal MeasureTheory NNReal Topology

namespace VitaliFilterFamily

variable {X : Type*} [TopologicalSpace X] {m0 : MeasurableSpace X} {μ : Measure X}
  (v : VitaliFilterFamily μ)
  {E : Type*} [NormedAddCommGroup E]

/-- For almost every point `x`, sufficiently small sets in a Vitali family around `x` have positive
measure. (This is a nontrivial result, following from the covering property of Vitali families). -/
theorem ae_eventually_measure_pos :
    ∀ᵐ x ∂μ, ∀ᶠ a in v.filterAt x, 0 < μ a := by
  set s := {x | ∃ᶠ a in v.filterAt x, μ a = 0} with hs
  suffices μ s = 0 by simpa [ae_iff]
  have : v.IsFineSubfamilyOn (fun _ t ↦ μ t = 0) s := .of_forall fun x ↦ id
  rcases v.exists_aeCoveringOn this with ⟨ι, f, -, -, h⟩
  grw [f.measure_le_tsum]
  simp [h]

/-- For every point `x`, sufficiently small sets in a Vitali family around `x` have finite measure.
(This is a trivial result, following from the fact that the measure is locally finite). -/
theorem eventually_measure_lt_top [IsLocallyFiniteMeasure μ] (x : X) :
    ∀ᶠ a in v.filterAt x, μ a < ∞ :=
  (μ.finiteAt_nhds x).eventually.filter_mono (v.le_smallSets x)

/-!
### Upper estimates for an outer measure

In this section we prove some upper estimates on `ρ s`
for an outer measure `ρ` that is absolutely continuous w.r.t. `μ`.
-/

section OuterMeasure

/-- The lower limit of the ratio `ρ a / μ a` as `a` shrinks to `x` along a Vitali family.
Here `ρ` can be a measure or an outer measure.

If `ρ` is an outer measure that vanishes on `μ`-null sets, then
`ρ s ≤ ∫⁻ x in s, v.liminfRatio ρ x ∂μ` for all sets `s`,
see `VitaliFilterFamily.outerMeasure_le_lintegral_liminfRatio`.

If `ρ` is a locally finite measure, then this is almost everywhere equal
to the Radon-Nikodym derivative of `ρ` with respect to `μ`,
see `VitaliFilterFamily.liminfRatio_ae_eq_rnDeriv`.
So, in that case one should use `rnDeriv` instead of `liminfRatio`. -/
noncomputable def liminfRatio (ρ : OuterMeasure X) (x : X) : ℝ≥0∞ :=
  liminf (fun a ↦ ρ a / μ a) (v.filterAt x)

theorem liminfRatio_eq_of_tendsto {ρ : OuterMeasure X} {x : X} [(v.filterAt x).NeBot]
    {c : ℝ≥0∞} (h : Tendsto (fun a ↦ ρ a / μ a) (v.filterAt x) (𝓝 c)) :
    v.liminfRatio ρ x = c :=
  h.liminf_eq

theorem tendsto_liminfRatio {ρ : OuterMeasure X} {x : X}
    (h : ∃ c, Tendsto (fun a ↦ ρ a / μ a) (v.filterAt x) (𝓝 c)) :
    Tendsto (fun a ↦ ρ a / μ a) (v.filterAt x) (𝓝 (v.liminfRatio ρ x)) := by
  obtain ⟨c, hc⟩ := h
  rcases (v.filterAt x).eq_or_neBot with hbot | _
  · simp [hbot]
  · rwa [v.liminfRatio_eq_of_tendsto hc]

/-- If `v.liminfRatio ρ x < c`, then frequently `ρ a ≤ c * μ a` as `a` shrinks to `x`. -/
theorem frequently_le_mul_of_liminfRatio_lt {ρ : OuterMeasure X} {x : X} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : v.liminfRatio ρ x < c) :
    ∃ᶠ a in v.filterAt x, ρ a ≤ c * μ a :=
  (frequently_lt_of_liminf_lt (by isBoundedDefault) h).mono fun _a ha ↦
    (ENNReal.div_le_iff_le_mul (.inr hc) (.inr ha.ne_bot)).1 ha.le

variable {ρ : OuterMeasure X}

/-- Auxiliary statement for `outerMeasure_le_of_frequently_le` and
`outerMeasure_toMeasurable_le_of_frequently_le`. The assumption on `t` means that `t` is included,
up to a `ρ`-null set, in every measurable superset of `s`. -/
private theorem outerMeasure_le_of_frequently_le_aux
    (ν : Measure X) [OuterRegular ν] {s t : Set X} (hρ : ∀ ⦃t⦄, μ t = 0 → ρ t = 0)
    (ht : ∀ u, MeasurableSet u → s ⊆ u → ρ (t \ u) = 0)
    (hs : ∀ x ∈ s, ∃ᶠ a in v.filterAt x, ρ a ≤ ν a) : ρ t ≤ ν s := by
  -- this follows from a covering argument using the sets satisfying `ρ a ≤ ν a`.
  apply ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨U, sU, U_open, νU⟩ : ∃ (U : Set X), s ⊆ U ∧ IsOpen U ∧ ν U ≤ ν s + ε :=
    exists_isOpen_le_add s ν (by simpa using hε.ne')
  have : v.IsFineSubfamilyOn (fun _ t ↦ ρ t ≤ ν t ∧ t ⊆ U) s := .of_forall fun x hx ↦
      (hs x hx).and_eventually <| v.eventually_filterAt_subset_of_nhds (U_open.mem_nhds (sU hx))
  rcases v.exists_aeCoveringOn this with ⟨ι, f, -, -, hf⟩
  have := f.countable_index
  set W := ⋃ p, f.covering p
  calc
    ρ t ≤ ρ (W ∪ toMeasurable μ (s \ W)) := by
      refine measure_mono_ae <| ae_subset.mpr <| ht _ (by measurability) ?_
      grw [← subset_toMeasurable, union_sdiff_self, ← subset_union_right]
    _ ≤ ρ W := by
      refine measure_mono_ae <| ae_subset.mpr <| hρ ?_
      grw [union_sdiff_left, sdiff_subset, measure_toMeasurable, f.measure_sdiff_iUnion]
    _ ≤ ∑' x, ρ (f.covering x) := measure_iUnion_le _
    _ ≤ ∑' x, ν (f.covering x) := by grw [(hf _).left]
    _ = ν (⋃ x, f.covering x) := by
      rw [measure_iUnion f.pairwise_disjoint f.measurableSet_covering]
    _ ≤ ν U := by grw [iUnion_subset fun x ↦ (hf x).right]
    _ ≤ ν s + ε := νU

/-- Let `ρ` be an outer measure that vanishes on `μ`-null sets and let `ν` be an outer regular
measure. If, at every point of a set `s`, there are arbitrarily small sets `a` in a Vitali family
satisfying `ρ a ≤ ν a`, then `ρ s ≤ ν s`. -/
theorem outerMeasure_le_of_frequently_le
    (ν : Measure X) [OuterRegular ν] (hρ : ∀ ⦃t⦄, μ t = 0 → ρ t = 0) (s : Set X)
    (hs : ∀ x ∈ s, ∃ᶠ a in v.filterAt x, ρ a ≤ ν a) : ρ s ≤ ν s :=
  v.outerMeasure_le_of_frequently_le_aux ν hρ (fun u _ hsu ↦ by simp [sdiff_eq_bot_iff.2 hsu]) hs

/-- Let `ρ` be an outer measure that vanishes on `μ`-null sets and let `ν` be an outer regular
measure. If, at every point of a set `s`, there are arbitrarily small sets `a` in a Vitali family
satisfying `ρ a ≤ ν a`, then `ρ (toMeasurable μ s) ≤ ν s`.
Note that `ρ (toMeasurable μ s)` can be larger than `ρ s`.

Compared to `outerMeasure_le_of_frequently_le`, we also assume `μ` to be an s-finite measure. -/
theorem outerMeasure_toMeasurable_le_of_frequently_le [SFinite μ] (ν : Measure X) [OuterRegular ν]
    (hρ : ∀ ⦃t⦄, μ t = 0 → ρ t = 0) (s : Set X)
    (hs : ∀ x ∈ s, ∃ᶠ a in v.filterAt x, ρ a ≤ ν a) : ρ (toMeasurable μ s) ≤ ν s := by
  refine v.outerMeasure_le_of_frequently_le_aux ν hρ (fun u hu hsu ↦ ?_) hs
  apply hρ
  rw [sdiff_eq, measure_toMeasurable_inter_of_sfinite hu.compl, ← sdiff_eq, sdiff_eq_empty.2 hsu,
    measure_empty]

end OuterMeasure

/-- If two measures `ρ ≪ μ` and `ν` have, at every point of a set `s`,
arbitrarily small sets in a Vitali family satisfying `ρ a ≤ ν a`,
then `ρ s ≤ ν s`. -/
theorem measure_le_of_frequently_le {ρ : Measure X} (ν : Measure X) [OuterRegular ν]
    (hρ : ρ ≪ μ) (s : Set X)
    (hs : ∀ x ∈ s, ∃ᶠ a in v.filterAt x, ρ a ≤ ν a) : ρ s ≤ ν s :=
  v.outerMeasure_le_of_frequently_le ν hρ s hs

theorem eventually_filterAt_integrableOn (x : X) {f : X → E} (hf : LocallyIntegrable f μ) :
    ∀ᶠ a in v.filterAt x, IntegrableOn f a μ :=
  (hf x).eventually.filter_mono <| v.le_smallSets x

section OuterMeasure

variable [SigmaFinite μ] [OuterRegular μ] {ρ : OuterMeasure X}

/-- Let `ρ` be an outer measure that vanishes on `μ`-null sets. Then `ρ s` is bounded by the
lower Lebesgue integral of `v.liminfRatio ρ` over `s`.

Note that `v.liminfRatio ρ` need not be measurable, and `MeasureTheory.lintegral`
is the _lower_ Lebesgue integral. -/
theorem outerMeasure_le_lintegral_liminfRatio (hρ : ∀ ⦃t⦄, μ t = 0 → ρ t = 0) (s : Set X) :
    ρ s ≤ ∫⁻ x in s, v.liminfRatio ρ x ∂μ := by
  refine outerMeasure_le_setLIntegral_of_forall_mapsTo_Iio_apply_le_mul hρ (fun b hb t ht ↦ ?_) s
  have hb := hb.ne
  have : OuterRegular (b • μ) := .smul μ hb
  have := v.outerMeasure_toMeasurable_le_of_frequently_le (b • μ) hρ t fun x hx ↦
    v.frequently_le_mul_of_liminfRatio_lt hb (ht hx)
  simpa using this

/-- Let `ρ` be an outer measure that vanishes on `μ`-null sets.
If `v.liminfRatio ρ x = 0` for all `x ∈ s`, then `ρ s = 0`. -/
theorem outerMeasure_eq_zero_of_liminfRatio_eq_zero (hρ : ∀ ⦃t⦄, μ t = 0 → ρ t = 0) {s : Set X}
    (h : ∀ x ∈ s, v.liminfRatio ρ x = 0) : ρ s = 0 := by
  grw [v.outerMeasure_le_lintegral_liminfRatio hρ, setLIntegral_eq_zero h]

end OuterMeasure

section

variable {ρ : Measure X}

/-- If a measure `ρ` is singular with respect to `μ`, then for `μ` almost every `x`, the ratio
`ρ a / μ a` tends to zero when `a` shrinks to `x` along the Vitali family. This makes sense
as `μ a` is eventually positive by `ae_eventually_measure_pos`. -/
theorem ae_eventually_measure_zero_of_singular [ρ.OuterRegular] (hρ : ρ ⟂ₘ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => ρ a / μ a) (v.filterAt x) (𝓝 0) := by
  have A {ε : ℝ≥0∞} (hε₀ : ε > 0) (hε_top : ε < ∞) :
      ∀ᵐ x ∂μ, ∀ᶠ a in v.filterAt x, ρ a / μ a < ε := by
    set s := {x | ∃ᶠ s in v.filterAt x, ε ≤ ρ s / μ s}
    suffices μ s ≤ 0 by simpa [s, ae_iff]
    obtain ⟨o, -, ρo, μo⟩ : ∃ o : Set X, MeasurableSet o ∧ ρ o = 0 ∧ μ oᶜ = 0 := hρ
    calc
      μ s ≤ μ (s ∩ o) := by
        grw [measure_le_inter_add_sdiff μ s o, sdiff_subset_compl, μo, add_zero]
      _ = ε⁻¹ * (ε • μ) (s ∩ o) := by
        rw [smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hε₀.ne' hε_top.ne, one_mul]
      _ ≤ ε⁻¹ * ρ (s ∩ o) := by
        gcongr _ * ?_
        refine v.measure_le_of_frequently_le ρ smul_absolutelyContinuous _ ?_
        intro x hx
        simp only [s, mem_inter_iff, mem_ofPred_eq, smul_apply, smul_eq_mul] at hx ⊢
        exact hx.1.mono fun _ ↦ ENNReal.mul_le_of_le_div
      _ ≤ ε⁻¹ * ρ o := by gcongr; apply inter_subset_right
      _ = 0 := by rw [ρo, mul_zero]
  obtain ⟨u, -, hu, u_lim⟩ :
    ∃ u : ℕ → ℝ≥0∞, StrictAnti u ∧ (∀ n, u n ∈ Ioo 0 ∞ ∩ univ) ∧ Tendsto u atTop (𝓝 0) :=
    dense_univ.exists_seq_strictAnti_tendsto_of_lt ENNReal.zero_lt_top
  simp only [inter_univ, mem_Ioo] at hu
  have B : ∀ᵐ x ∂μ, ∀ n, ∀ᶠ a in v.filterAt x, ρ a / μ a < u n := ae_all_iff.2 fun n ↦
    A (hu n).1 (hu n).2
  filter_upwards [B]
  intro x hx
  refine ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.2 fun ε hε ↦ ?_
  simp only [mem_Iic]
  obtain ⟨n, hn⟩ : ∃ n, u n < ε := ((tendsto_order.1 u_lim).2 ε hε).exists
  filter_upwards [hx n] with a ha
  grw [ha, hn]

section AbsolutelyContinuous

variable (hρ : ρ ≪ μ)
include hρ

/-- Lower estimate: if `ρ ≪ μ`, then `ρ.rnDeriv μ ≤ v.liminfRatio ρ` almost everywhere.
This follows from `outerMeasure_le_lintegral_liminfRatio`. -/
private theorem rnDeriv_aeLE_liminfRatio [SigmaFinite μ] [μ.OuterRegular] :
    ρ.rnDeriv μ ≤ᵐ[μ] v.liminfRatio ρ.toOuterMeasure := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_rnDeriv ρ μ) fun s _ _ ↦ ?_
  grw [Measure.setLIntegral_rnDeriv_le, ← coe_toOuterMeasure]
  exact v.outerMeasure_le_lintegral_liminfRatio hρ s

/-- Upper estimate: if `ρ ≪ μ`, then the upper limit of `ρ a / μ a` is at most `ρ.rnDeriv μ x`
for almost every `x`. -/
private theorem limsup_aeLE_rnDeriv [SigmaFinite μ] [SigmaFinite ρ] [ρ.OuterRegular] :
    (limsup (fun a ↦ ρ a / μ a) <| v.filterAt ·) ≤ᵐ[μ] ρ.rnDeriv μ := by
  rw [eventuallyLE_iff_forall_eventually_le_or_ge]
  intro q
  simp only [ae_iff, not_or, not_le]
  set s := {x | q < limsup (fun a ↦ ρ a / μ a) (v.filterAt x)} ∩ ρ.rnDeriv μ ⁻¹' Iio q
  set t := fun n ↦ ρ.rnDeriv μ ⁻¹' Iio q ∩ spanningSets ρ n
  suffices ∀ n, μ (toMeasurable μ s ∩ t n) = 0 by
    calc
      μ s = μ (⋃ n, s ∩ t n) := by
        simp [s, t, ← inter_iUnion, iUnion_spanningSets]
      _ = 0 := by
        refine measure_iUnion_null fun n ↦ ?_
        gconvert this n
        apply subset_toMeasurable
  intro n
  apply measure_eq_zero_of_setLIntegral_le_of_ae_lt (f := ρ.rnDeriv μ) (g := fun _ ↦ q)
  · measurability
  · grw [setLIntegral_rnDeriv_le]
    gconvert (measure_spanningSets_lt_top ρ n).ne
    order
  · rw [ae_restrict_iff (by measurability)]
    exact .of_forall fun x hx ↦ hx.2.1
  · rw [setLIntegral_const, measure_toMeasurable_inter_of_sfinite (by measurability),
      ← smul_eq_mul, ← smul_apply, setLIntegral_rnDeriv hρ]
    grw [← subset_toMeasurable]
    refine v.measure_le_of_frequently_le ρ smul_absolutelyContinuous _ fun x hx ↦ ?_
    exact frequently_lt_of_lt_limsup (by isBoundedDefault) hx.1.1 |>.mono fun x hx ↦
      ENNReal.mul_lt_of_lt_div hx |>.le

end AbsolutelyContinuous

variable (ρ)
variable [SigmaFinite μ] [μ.OuterRegular] [SigmaFinite ρ] [ρ.OuterRegular]

/-- Main theorem on differentiation of measures: given a Vitali family `v` for a locally finite
measure `μ`, and another locally finite measure `ρ`, then for `μ`-almost every `x` the
ratio `ρ a / μ a` converges, when `a` shrinks to `x` along the Vitali family, towards the
Radon-Nikodym derivative of `ρ` with respect to `μ`. -/
theorem ae_tendsto_rnDeriv :
    ∀ᵐ x ∂μ, Tendsto (fun a => ρ a / μ a) (v.filterAt x) (𝓝 (ρ.rnDeriv μ x)) := by
  let t := μ.withDensity (ρ.rnDeriv μ)
  have eq_add : ρ = ρ.singularPart μ + t := haveLebesgueDecomposition_add _ _
  have A : ∀ᵐ x ∂μ, Tendsto (fun a => ρ.singularPart μ a / μ a) (v.filterAt x) (𝓝 0) :=
    v.ae_eventually_measure_zero_of_singular (mutuallySingular_singularPart ρ μ)
  have B : ∀ᵐ x ∂μ, t.rnDeriv μ x = ρ.rnDeriv μ x :=
    rnDeriv_withDensity μ (measurable_rnDeriv ρ μ)
  have C : ∀ᵐ x ∂μ, Tendsto (fun a => t a / μ a) (v.filterAt x) (𝓝 (t.rnDeriv μ x)) := by
    have ht_cont : t ≪ μ := withDensity_absolutelyContinuous _ _
    filter_upwards [v.rnDeriv_aeLE_liminfRatio ht_cont, v.limsup_aeLE_rnDeriv ht_cont]
      with x hx_inf hx_sup
    exact tendsto_of_le_liminf_of_limsup_le hx_inf hx_sup
  filter_upwards [A, B, C] with _ Ax Bx Cx
  convert Ax.add Cx using 1
  · ext1 a
    conv_lhs => rw [eq_add]
    simp [ENNReal.add_div]
  · simp only [Bx, zero_add]

/-- For a locally finite measure `ρ`, the lower limit `v.liminfRatio ρ` of `ρ a / μ a` is almost
everywhere equal to the Radon-Nikodym derivative of `ρ` with respect to `μ`. -/
theorem liminfRatio_ae_eq_rnDeriv [v.AENeBot] :
    v.liminfRatio ρ.toOuterMeasure =ᵐ[μ] ρ.rnDeriv μ := by
  filter_upwards [v.ae_tendsto_rnDeriv ρ, v.ae_neBot_filterAt] with x hx _
    using v.liminfRatio_eq_of_tendsto hx

/-! ### Lebesgue density points -/

/-- Given a measurable set `s`, then `μ (s ∩ a) / μ a` converges when `a` shrinks to a typical
point `x` along a Vitali family. The limit is `1` for `x ∈ s` and `0` for `x ∉ s`. This shows that
almost every point of `s` is a Lebesgue density point for `s`. A version for non-measurable sets
holds, but it only gives the first conclusion, see `ae_tendsto_measure_inter_div`. -/
theorem ae_tendsto_measure_inter_div_of_measurableSet {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, Tendsto (fun a => μ (s ∩ a) / μ a) (v.filterAt x) (𝓝 (s.indicator 1 x)) := by
  filter_upwards [ae_tendsto_rnDeriv v (μ.restrict s), rnDeriv_restrict_self μ hs]
  intro x hx h'x
  simpa only [h'x, restrict_apply' hs, inter_comm] using hx

/-- Given an arbitrary set `s`, then `μ (s ∩ a) / μ a` converges to `1` when `a` shrinks to a
typical point of `s` along a Vitali family. This shows that almost every point of `s` is a
Lebesgue density point for `s`. A stronger version for measurable sets is given
in `ae_tendsto_measure_inter_div_of_measurableSet`. -/
theorem ae_tendsto_measure_inter_div (s : Set X) :
    ∀ᵐ x ∂μ.restrict s, Tendsto (fun a => μ (s ∩ a) / μ a) (v.filterAt x) (𝓝 1) := by
  let t := toMeasurable μ s
  have A :
    ∀ᵐ x ∂μ.restrict s,
      Tendsto (fun a => μ (t ∩ a) / μ a) (v.filterAt x) (𝓝 (t.indicator 1 x)) := by
    apply ae_mono restrict_le_self
    exact v.ae_tendsto_measure_inter_div_of_measurableSet (measurableSet_toMeasurable μ s)
  have B : ∀ᵐ x ∂μ.restrict s, t.indicator 1 x = (1 : ℝ≥0∞) := by
    refine ae_restrict_of_ae_restrict_of_subset (subset_toMeasurable μ s) ?_
    filter_upwards [ae_restrict_mem (measurableSet_toMeasurable μ s)] with _ hx
    rw [indicator_of_mem hx, Pi.one_apply]
  filter_upwards [A, B] with x hx h'x
  rw [h'x] at hx
  apply hx.congr' _
  filter_upwards [v.eventually_filterAt_measurableSet x] with _ ha
  congr 1
  exact measure_toMeasurable_inter_of_sfinite ha _

/-! ### Lebesgue differentiation theorem -/

theorem ae_tendsto_lintegral_div' [OpensMeasurableSpace X] {f : X → ℝ≥0∞}
    (hf : Measurable f) (h'f : (∫⁻ y, f y ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, f y ∂μ) / μ a) (v.filterAt x) (𝓝 (f x)) := by
  let ρ := μ.withDensity f
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_withDensity h'f
  have hρ_reg : OuterRegular ρ := .withDensity_of_lintegral_ne_top h'f
  filter_upwards [ae_tendsto_rnDeriv v ρ, rnDeriv_withDensity μ hf] with x hx h'x
  rw [← h'x]
  apply hx.congr' _
  filter_upwards [v.eventually_filterAt_measurableSet x] with a ha
  rw [← withDensity_apply f ha]

theorem ae_tendsto_lintegral_div [OpensMeasurableSpace X] {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (h'f : (∫⁻ y, f y ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, f y ∂μ) / μ a) (v.filterAt x) (𝓝 (f x)) := by
  have A : (∫⁻ y, hf.mk f y ∂μ) ≠ ∞ := by
    convert h'f using 1
    apply lintegral_congr_ae
    exact hf.ae_eq_mk.symm
  filter_upwards [v.ae_tendsto_lintegral_div' hf.measurable_mk A, hf.ae_eq_mk] with x hx h'x
  rw [h'x]
  convert hx using 1
  ext1 a
  congr 1
  apply lintegral_congr_ae
  exact ae_restrict_of_ae hf.ae_eq_mk

theorem ae_tendsto_lintegral_eNorm_sub_div'_of_integrable [OpensMeasurableSpace X]
    {f : X → E} (hf : Integrable f μ)
    (h'f : StronglyMeasurable f) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, ‖f y - f x‖ₑ ∂μ) / μ a) (v.filterAt x) (𝓝 0) := by
  /- For every `c`, then `(∫⁻ y in a, ‖f y - c‖ₑ ∂μ) / μ a` tends almost everywhere to `‖f x - c‖`.
    We apply this to a countable set of `c` which is dense in the range of `f`, to deduce the
    desired convergence.
    A minor technical inconvenience is that constants are not integrable, so to apply previous
    lemmas we need to replace `c` with the restriction of `c` to a finite measure set `A n` in the
    above sketch. -/
  rcases nonempty_finiteSpanningSetsIn_isOpen_of_outerRegular μ with ⟨A⟩
  rcases h'f.isSeparable_range with ⟨t, t_count, ht⟩
  have main :
    ∀ᵐ x ∂μ,
      ∀ n : ℕ, ∀ c ∈ t,
        Tendsto (fun a => (∫⁻ y in a, ‖f y - (A.set n).indicator (fun _ => c) y‖ₑ ∂μ) / μ a)
          (v.filterAt x) (𝓝 ‖f x - (A.set n).indicator (fun _ => c) x‖ₑ) := by
    simp_rw [ae_all_iff, ae_ball_iff t_count]
    intro n c _
    apply ae_tendsto_lintegral_div'
    · refine (h'f.sub ?_).eNorm
      exact stronglyMeasurable_const.indicator (IsOpen.measurableSet (A.set_mem n))
    · apply ne_of_lt
      calc
        ∫⁻ y, ‖f y - (A.set n).indicator (fun _ : X => c) y‖ₑ ∂μ
          ≤ ∫⁻ y, ‖f y‖ₑ + ‖(A.set n).indicator (fun _ : X => c) y‖ₑ ∂μ :=
          lintegral_mono fun x ↦ eNorm_sub_le
        _ = ∫⁻ y, ‖f y‖ₑ ∂μ + ∫⁻ y, ‖(A.set n).indicator (fun _ : X => c) y‖ₑ ∂μ :=
          lintegral_add_left h'f.eNorm _
        _ < ∞ + ∞ :=
          haveI I : Integrable ((A.set n).indicator fun _ : X => c) μ := by
            simp only [integrable_indicator_iff (IsOpen.measurableSet (A.set_mem n)),
              integrableOn_const_iff (C := c), A.finite n, or_true]
          ENNReal.add_lt_add hf.2 I.2
  filter_upwards [main, v.ae_eventually_measure_pos] with x hx h'x
  have M c (hc : c ∈ t) :
      Tendsto (fun a => (∫⁻ y in a, ‖f y - c‖ₑ ∂μ) / μ a) (v.filterAt x) (𝓝 ‖f x - c‖ₑ) := by
    obtain ⟨n, xn⟩ : ∃ n, x ∈ A.set n := A.exists_mem x
    specialize hx n c hc
    simp only [xn, indicator_of_mem] at hx
    apply hx.congr' _
    filter_upwards [v.eventually_filterAt_subset_of_nhds (IsOpen.mem_nhds (A.set_mem n) xn),
      v.eventually_filterAt_measurableSet x] with a ha h'a
    congr 1
    apply setLIntegral_congr_fun h'a (fun y hy ↦ ?_)
    simp only [ha hy, indicator_of_mem]
  apply ENNReal.tendsto_nhds_zero.2 fun ε εpos => ?_
  obtain ⟨c, ct, xc⟩ : ∃ c ∈ t, ‖f x - c‖ₑ < ε / 2 := by
    simp_rw [← eDist_eq_eNorm_sub]
    have : f x ∈ closure t := ht (mem_range_self _)
    exact EMetric.mem_closure_iff.1 this (ε / 2) (ENNReal.half_pos (ne_of_gt εpos))
  filter_upwards [(tendsto_order.1 (M c ct)).2 (ε / 2) xc, h'x, v.eventually_measure_lt_top x] with
    a ha h'a h''a
  apply ENNReal.div_le_of_le_mul
  calc
    (∫⁻ y in a, ‖f y - f x‖ₑ ∂μ) ≤ ∫⁻ y in a, ‖f y - c‖ₑ + ‖f x - c‖ₑ ∂μ := by
      apply lintegral_mono fun x => ?_
      simpa only [← eDist_eq_eNorm_sub] using edist_triangle_right _ _ _
    _ = (∫⁻ y in a, ‖f y - c‖ₑ ∂μ) + ∫⁻ _ in a, ‖f x - c‖ₑ ∂μ :=
      (lintegral_add_right _ measurable_const)
    _ ≤ ε / 2 * μ a + ε / 2 * μ a := by
      gcongr
      · rw [ENNReal.div_lt_iff (Or.inl h'a.ne') (Or.inl h''a.ne)] at ha
        exact ha.le
      · simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, univ_inter]
        gcongr
    _ = ε * μ a := by rw [← add_mul, ENNReal.add_halves]

theorem ae_tendsto_lintegral_eNorm_sub_div_of_integrable [OpensMeasurableSpace X] {f : X → E}
    (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, ‖f y - f x‖ₑ ∂μ) / μ a) (v.filterAt x) (𝓝 0) := by
  have I : Integrable (hf.1.mk f) μ := hf.congr hf.1.ae_eq_mk
  filter_upwards [v.ae_tendsto_lintegral_eNorm_sub_div'_of_integrable I hf.1.stronglyMeasurable_mk,
    hf.1.ae_eq_mk] with x hx h'x
  apply hx.congr _
  intro a
  congr 1
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [hf.1.ae_eq_mk] with y hy
  rw [hy, h'x]

theorem ae_tendsto_lintegral_eNorm_sub_div [OpensMeasurableSpace X]
    {f : X → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, ‖f y - f x‖ₑ ∂μ) / μ a) (v.filterAt x) (𝓝 0) := by
  have (x : X) : ∃ u, IsOpen u ∧ x ∈ u ∧ IntegrableOn f u μ := by
    rcases hf x with ⟨s, hs, hfs⟩
    rcases mem_nhds_iff.1 hs with ⟨u, hus, u_open, hxu⟩
    exact ⟨u, u_open, hxu, hfs.mono_set hus⟩
  choose u u_open mem_u hu using this
  rcases v.exists_countable_ae_neBot_imp_mem_biUnion_nhds fun z ↦ (u_open z).mem_nhds (mem_u z)
    with ⟨t, t_count, ht⟩
  have (z : X) : ∀ᵐ x ∂μ,
      Tendsto (fun a => (∫⁻ y in a, ‖(u z).indicator f y - (u z).indicator f x‖ₑ ∂μ) / μ a)
      (v.filterAt x) (𝓝 0) := by
    apply ae_tendsto_lintegral_eNorm_sub_div_of_integrable
    exact (integrable_indicator_iff (u_open z).measurableSet).2 (hu z)
  filter_upwards [(ae_ball_iff t_count).2 fun z _ ↦ this z, ht] with x hx hxt
  rcases (v.filterAt x).eq_or_neBot with hbot | hne
  · simp [hbot]
  obtain ⟨z, hz, hn⟩ : ∃ z ∈ t, x ∈ u z := by
    simpa only [mem_iUnion, exists_prop] using hxt hne
  apply Tendsto.congr' _ (hx z hz)
  filter_upwards [v.eventually_filterAt_subset_of_nhds ((u_open z).mem_nhds hn),
    v.eventually_filterAt_measurableSet x] with a ha h'a
  congr 1
  refine setLIntegral_congr_fun h'a (fun y hy ↦ ?_)
  rw [indicator_of_mem (ha hy) f, indicator_of_mem hn f]

/-- _Lebesgue differentiation theorem_: for almost every point `x`, the
average of `‖f y - f x‖` on `a` tends to `0` as `a` shrinks to `x` along a Vitali family. -/
theorem ae_tendsto_average_norm_sub [OpensMeasurableSpace X]
    {f : X → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => ⨍ y in a, ‖f y - f x‖ ∂μ) (v.filterAt x) (𝓝 0) := by
  filter_upwards [v.ae_tendsto_lintegral_eNorm_sub_div hf] with x hx
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  simp only [ENNReal.toReal_zero] at this
  apply Tendsto.congr' _ this
  filter_upwards [v.eventually_measure_lt_top x, v.eventually_filterAt_integrableOn x hf]
    with a h'a h''a
  simp only [Function.comp_apply, ENNReal.toReal_div, setAverage_eq, div_eq_inv_mul]
  have A : IntegrableOn (fun y => (‖f y - f x‖₊ : ℝ)) a μ := by
    simp_rw [coe_nnNorm]
    exact (h''a.sub (integrableOn_const h'a.ne)).norm
  dsimp [eNorm]
  rw [lintegral_coe_eq_integral _ A, ENNReal.toReal_ofReal (by positivity)]
  simp only [coe_nnNorm, measureReal_def]

/-- _Lebesgue differentiation theorem_: for almost every point `x`, the
average of `f` on `a` tends to `f x` as `a` shrinks to `x` along a Vitali family. -/
theorem ae_tendsto_average [OpensMeasurableSpace X]
    [NormedSpace ℝ E] [CompleteSpace E] {f : X → E}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => ⨍ y in a, f y ∂μ) (v.filterAt x) (𝓝 (f x)) := by
  filter_upwards [v.ae_tendsto_average_norm_sub hf, v.ae_eventually_measure_pos] with x hx h'x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) ?_ hx
  filter_upwards [h'x, v.eventually_measure_lt_top x, v.eventually_filterAt_integrableOn x hf]
    with a ha h'a h''a
  nth_rw 1 [← setAverage_const ha.ne' h'a.ne (f x)]
  simp_rw [setAverage_eq']
  rw [← integral_sub]
  · exact norm_integral_le_integral_norm _
  · exact (integrable_inv_smul_measure ha.ne' h'a.ne).2 h''a
  · exact (integrable_inv_smul_measure ha.ne' h'a.ne).2 (integrableOn_const h'a.ne)

end

end VitaliFilterFamily

/-!
### Differentiation along a `VitaliFamily`

In this section we apply the theorems about `VitaliFilterFamily` to `v.toVitaliFilterFamily`,
where `v : VitaliFamily μ` is a Vitali family on a second countable metric space.
-/

namespace VitaliFamily

variable {X : Type*} [PseudoMetricSpace X] {m0 : MeasurableSpace X} {μ : Measure X}
  (v : VitaliFamily μ)
  {E : Type*} [NormedAddCommGroup E]

/-- For almost every point `x`, sufficiently small sets in a Vitali family around `x` have positive
measure. (This is a nontrivial result, following from the covering property of Vitali families). -/
theorem ae_eventually_measure_pos [SecondCountableTopology X] :
    ∀ᵐ x ∂μ, ∀ᶠ a in v.filterAt x, 0 < μ a :=
  v.toVitaliFilterFamily.ae_eventually_measure_pos

/-- For every point `x`, sufficiently small sets in a Vitali family around `x` have finite measure.
(This is a trivial result, following from the fact that the measure is locally finite). -/
theorem eventually_measure_lt_top [IsLocallyFiniteMeasure μ] (x : X) :
    ∀ᶠ a in v.filterAt x, μ a < ∞ :=
  (μ.finiteAt_nhds x).eventually.filter_mono inf_le_left

theorem eventually_filterAt_integrableOn (x : X) {f : X → E} (hf : LocallyIntegrable f μ) :
    ∀ᶠ a in v.filterAt x, IntegrableOn f a μ :=
  (hf x).eventually.filter_mono inf_le_left

/-- The lower limit of the ratio `ρ a / μ a` as `a` shrinks to `x` along a Vitali family.
Here `ρ` can be a measure or an outer measure.

If `ρ` is an outer measure that vanishes on `μ`-null sets, then
`ρ s ≤ ∫⁻ x in s, v.liminfRatio ρ x ∂μ` for all sets `s`,
see `VitaliFamily.outerMeasure_le_lintegral_liminfRatio`.

If `ρ` is a locally finite measure, then this is almost everywhere equal
to the Radon-Nikodym derivative of `ρ` with respect to `μ`,
see `VitaliFamily.liminfRatio_ae_eq_rnDeriv`.
So, in that case one should use `rnDeriv` instead of `liminfRatio`. -/
noncomputable def liminfRatio (ρ : OuterMeasure X) (x : X) : ℝ≥0∞ :=
  liminf (fun a ↦ ρ a / μ a) (v.filterAt x)

@[deprecated liminfRatio (since := "2026-11-18")] alias limRatio := liminfRatio

@[simp]
theorem liminfRatio_toVitaliFilterFamily [SecondCountableTopology X] (ρ : OuterMeasure X) :
    v.toVitaliFilterFamily.liminfRatio ρ = v.liminfRatio ρ :=
  rfl

section OuterMeasure

variable {ρ : OuterMeasure X}

theorem liminfRatio_eq_of_tendsto {x : X} {c : ℝ≥0∞}
    (h : Tendsto (fun a ↦ ρ a / μ a) (v.filterAt x) (𝓝 c)) : v.liminfRatio ρ x = c :=
  h.liminf_eq

theorem tendsto_liminfRatio {x : X}
    (h : ∃ c, Tendsto (fun a ↦ ρ a / μ a) (v.filterAt x) (𝓝 c)) :
    Tendsto (fun a ↦ ρ a / μ a) (v.filterAt x) (𝓝 (v.liminfRatio ρ x)) := by
  obtain ⟨c, hc⟩ := h
  rwa [v.liminfRatio_eq_of_tendsto hc]

/-- If `v.liminfRatio ρ x < c`, then frequently `ρ a ≤ c * μ a` as `a` shrinks to `x`. -/
theorem frequently_le_mul_of_liminfRatio_lt {x : X} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : v.liminfRatio ρ x < c) : ∃ᶠ a in v.filterAt x, ρ a ≤ c * μ a :=
  (frequently_lt_of_liminf_lt (by isBoundedDefault) h).mono fun _a ha ↦
    (ENNReal.div_le_iff_le_mul (.inr hc) (.inr ha.ne_bot)).1 ha.le

end OuterMeasure

section OuterMeasure

variable [SecondCountableTopology X] {ρ : OuterMeasure X}

/-- A version of `VitaliFilterFamily.outerMeasure_le_of_frequently_le` for a `VitaliFamily`. -/
theorem outerMeasure_le_of_frequently_le
    (ν : Measure X) [OuterRegular ν] (hρ : ∀ ⦃t⦄, μ t = 0 → ρ t = 0) (s : Set X)
    (hs : ∀ x ∈ s, ∃ᶠ a in v.filterAt x, ρ a ≤ ν a) : ρ s ≤ ν s :=
  v.toVitaliFilterFamily.outerMeasure_le_of_frequently_le ν hρ s hs

/-- A version of `VitaliFilterFamily.outerMeasure_toMeasurable_le_of_frequently_le`
for a `VitaliFamily`. -/
theorem outerMeasure_toMeasurable_le_of_frequently_le [SFinite μ] (ν : Measure X) [OuterRegular ν]
    (hρ : ∀ ⦃t⦄, μ t = 0 → ρ t = 0) (s : Set X)
    (hs : ∀ x ∈ s, ∃ᶠ a in v.filterAt x, ρ a ≤ ν a) : ρ (toMeasurable μ s) ≤ ν s :=
  v.toVitaliFilterFamily.outerMeasure_toMeasurable_le_of_frequently_le ν hρ s hs

/-- If two measures `ρ ≪ μ` and `ν` have, at every point of a set `s`,
arbitrarily small sets in a Vitali family satisfying `ρ a ≤ ν a`,
then `ρ s ≤ ν s`. -/
theorem measure_le_of_frequently_le {ρ : Measure X}
    (ν : Measure X) [OuterRegular ν] (hρ : ρ ≪ μ) (s : Set X)
    (hs : ∀ x ∈ s, ∃ᶠ a in v.filterAt x, ρ a ≤ ν a) : ρ s ≤ ν s :=
  v.toVitaliFilterFamily.measure_le_of_frequently_le ν hρ s hs

end OuterMeasure

section OuterMeasure

variable [SecondCountableTopology X] [SigmaFinite μ] [OuterRegular μ] {ρ : OuterMeasure X}

/-- Let `ρ` be an outer measure that vanishes on `μ`-null sets. Then `ρ s` is bounded by the
lower Lebesgue integral of `v.liminfRatio ρ` over `s`.

This is a version of `VitaliFilterFamily.outerMeasure_le_lintegral_liminfRatio`
for a `VitaliFamily`. -/
theorem outerMeasure_le_lintegral_liminfRatio (hρ : ∀ ⦃t⦄, μ t = 0 → ρ t = 0) (s : Set X) :
    ρ s ≤ ∫⁻ x in s, v.liminfRatio ρ x ∂μ :=
  v.toVitaliFilterFamily.outerMeasure_le_lintegral_liminfRatio hρ s

/-- Let `ρ` be an outer measure that vanishes on `μ`-null sets.
If `v.liminfRatio ρ x = 0` for all `x ∈ s`, then `ρ s = 0`. -/
theorem outerMeasure_eq_zero_of_liminfRatio_eq_zero (hρ : ∀ ⦃t⦄, μ t = 0 → ρ t = 0) {s : Set X}
    (h : ∀ x ∈ s, v.liminfRatio ρ x = 0) : ρ s = 0 :=
  v.toVitaliFilterFamily.outerMeasure_eq_zero_of_liminfRatio_eq_zero hρ h

end OuterMeasure

section

variable [SecondCountableTopology X] [BorelSpace X] {ρ : Measure X} [IsLocallyFiniteMeasure ρ]

/-- If a measure `ρ` is singular with respect to `μ`, then for `μ` almost every `x`, the ratio
`ρ a / μ a` tends to zero when `a` shrinks to `x` along the Vitali family. This makes sense
as `μ a` is eventually positive by `ae_eventually_measure_pos`. -/
theorem ae_eventually_measure_zero_of_singular (hρ : ρ ⟂ₘ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => ρ a / μ a) (v.filterAt x) (𝓝 0) :=
  v.toVitaliFilterFamily.ae_eventually_measure_zero_of_singular hρ

variable [IsLocallyFiniteMeasure μ] (ρ)

/-- Main theorem on differentiation of measures: given a Vitali family `v` for a locally finite
measure `μ`, and another locally finite measure `ρ`, then for `μ`-almost every `x` the
ratio `ρ a / μ a` converges, when `a` shrinks to `x` along the Vitali family, towards the
Radon-Nikodym derivative of `ρ` with respect to `μ`. -/
theorem ae_tendsto_rnDeriv :
    ∀ᵐ x ∂μ, Tendsto (fun a => ρ a / μ a) (v.filterAt x) (𝓝 (ρ.rnDeriv μ x)) :=
  v.toVitaliFilterFamily.ae_tendsto_rnDeriv ρ

/-- For a locally finite measure `ρ`, the lower limit `v.liminfRatio ρ` of `ρ a / μ a` is almost
everywhere equal to the Radon-Nikodym derivative of `ρ` with respect to `μ`. -/
theorem liminfRatio_ae_eq_rnDeriv : v.liminfRatio ρ.toOuterMeasure =ᵐ[μ] ρ.rnDeriv μ :=
  v.toVitaliFilterFamily.liminfRatio_ae_eq_rnDeriv ρ

/-- Given a measurable set `s`, then `μ (s ∩ a) / μ a` converges when `a` shrinks to a typical
point `x` along a Vitali family. The limit is `1` for `x ∈ s` and `0` for `x ∉ s`. This shows that
almost every point of `s` is a Lebesgue density point for `s`. A version for non-measurable sets
holds, but it only gives the first conclusion, see `ae_tendsto_measure_inter_div`. -/
theorem ae_tendsto_measure_inter_div_of_measurableSet {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, Tendsto (fun a => μ (s ∩ a) / μ a) (v.filterAt x) (𝓝 (s.indicator 1 x)) :=
  v.toVitaliFilterFamily.ae_tendsto_measure_inter_div_of_measurableSet hs

/-- Given an arbitrary set `s`, then `μ (s ∩ a) / μ a` converges to `1` when `a` shrinks to a
typical point of `s` along a Vitali family. This shows that almost every point of `s` is a
Lebesgue density point for `s`. A stronger version for measurable sets is given
in `ae_tendsto_measure_inter_div_of_measurableSet`. -/
theorem ae_tendsto_measure_inter_div (s : Set X) :
    ∀ᵐ x ∂μ.restrict s, Tendsto (fun a => μ (s ∩ a) / μ a) (v.filterAt x) (𝓝 1) :=
  v.toVitaliFilterFamily.ae_tendsto_measure_inter_div s

theorem ae_tendsto_lintegral_div' {f : X → ℝ≥0∞} (hf : Measurable f) (h'f : (∫⁻ y, f y ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, f y ∂μ) / μ a) (v.filterAt x) (𝓝 (f x)) :=
  v.toVitaliFilterFamily.ae_tendsto_lintegral_div' hf h'f

theorem ae_tendsto_lintegral_div {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) (h'f : (∫⁻ y, f y ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, f y ∂μ) / μ a) (v.filterAt x) (𝓝 (f x)) :=
  v.toVitaliFilterFamily.ae_tendsto_lintegral_div hf h'f

theorem ae_tendsto_lintegral_eNorm_sub_div'_of_integrable {f : X → E} (hf : Integrable f μ)
    (h'f : StronglyMeasurable f) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, ‖f y - f x‖ₑ ∂μ) / μ a) (v.filterAt x) (𝓝 0) :=
  v.toVitaliFilterFamily.ae_tendsto_lintegral_eNorm_sub_div'_of_integrable hf h'f

@[deprecated (since := "2026-11-06")]
alias ae_tendsto_lintegral_enorm_sub_div'_of_integrable :=
  ae_tendsto_lintegral_eNorm_sub_div'_of_integrable

theorem ae_tendsto_lintegral_eNorm_sub_div_of_integrable {f : X → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, ‖f y - f x‖ₑ ∂μ) / μ a) (v.filterAt x) (𝓝 0) :=
  v.toVitaliFilterFamily.ae_tendsto_lintegral_eNorm_sub_div_of_integrable hf

@[deprecated (since := "2026-11-06")]
alias ae_tendsto_lintegral_enorm_sub_div_of_integrable :=
  ae_tendsto_lintegral_eNorm_sub_div_of_integrable

theorem ae_tendsto_lintegral_eNorm_sub_div {f : X → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => (∫⁻ y in a, ‖f y - f x‖ₑ ∂μ) / μ a) (v.filterAt x) (𝓝 0) :=
  v.toVitaliFilterFamily.ae_tendsto_lintegral_eNorm_sub_div hf

@[deprecated (since := "2026-11-06")]
alias ae_tendsto_lintegral_enorm_sub_div := ae_tendsto_lintegral_eNorm_sub_div

/-- _Lebesgue differentiation theorem_: for almost every point `x`, the
average of `‖f y - f x‖` on `a` tends to `0` as `a` shrinks to `x` along a Vitali family. -/
theorem ae_tendsto_average_norm_sub {f : X → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => ⨍ y in a, ‖f y - f x‖ ∂μ) (v.filterAt x) (𝓝 0) :=
  v.toVitaliFilterFamily.ae_tendsto_average_norm_sub hf

/-- _Lebesgue differentiation theorem_: for almost every point `x`, the
average of `f` on `a` tends to `f x` as `a` shrinks to `x` along a Vitali family. -/
theorem ae_tendsto_average [NormedSpace ℝ E] [CompleteSpace E] {f : X → E}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => ⨍ y in a, f y ∂μ) (v.filterAt x) (𝓝 (f x)) :=
  v.toVitaliFilterFamily.ae_tendsto_average hf

/-! ### Deprecated API

Theorems in this section were useful in a previous version of the proof.
The proof was simplified since then, but the theorems stay as deprecated for backward compatibility.
-/

section Deprecated

variable {ρ}

/-- A set of points `s` satisfying both `ρ a ≤ c * μ a` and `ρ a ≥ d * μ a` at arbitrarily small
sets in a Vitali family has measure `0` if `c < d`. Indeed, the first inequality should imply
that `ρ s ≤ c * μ s`, and the second one that `ρ s ≥ d * μ s`, a contradiction if `0 < μ s`. -/
@[deprecated "no replacement: either request undeprecation or copy to your project"
  (since := "2026-12-21")]
theorem null_of_frequently_le_of_frequently_ge (hρ : ρ ≪ μ) {c d : ℝ≥0∞} (hcd : c < d) (s : Set X)
    (hc : ∀ x ∈ s, ∃ᶠ a in v.filterAt x, ρ a ≤ c * μ a)
    (hd : ∀ x ∈ s, ∃ᶠ a in v.filterAt x, d * μ a ≤ ρ a) : μ s = 0 := by
  have := μ.isLocallyFiniteMeasure_smul hcd.ne_top
  apply measure_null_of_locally_null s fun x _ => ?_
  obtain ⟨o, xo, o_open, μo⟩ : ∃ o : Set X, x ∈ o ∧ IsOpen o ∧ μ o < ∞ :=
    Measure.exists_isOpen_measure_lt_top μ x
  refine ⟨s ∩ o, inter_mem_nhdsWithin _ (o_open.mem_nhds xo), ?_⟩
  let s' := s ∩ o
  by_contra h
  apply lt_irrefl (ρ s')
  calc
    ρ s' ≤ c * μ s' := v.measure_le_of_frequently_le (c • μ) hρ s' fun x hx ↦ hc x hx.1
    _ < d * μ s' := by gcongr; exact measure_ne_top_of_subset inter_subset_right μo.ne
    _ ≤ ρ s' := v.measure_le_of_frequently_le ρ smul_absolutelyContinuous s' fun x hx ↦ hd x hx.1

@[deprecated "use `liminfRatio_ae_eq_rnDeriv` and `ae_tendsto_rnDeriv`" (since := "2026-12-21")]
theorem ae_tendsto_limRatio (_hρ : ρ ≪ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun a => ρ a / μ a) (v.filterAt x)
      (𝓝 (v.liminfRatio ρ.toOuterMeasure x)) := by
  filter_upwards [v.ae_tendsto_rnDeriv ρ, v.liminfRatio_ae_eq_rnDeriv ρ] with x hx h'x
  rwa [h'x]

@[deprecated "use `liminfRatio_ae_eq_rnDeriv`" +typeChanged (since := "2026-12-21")]
theorem exists_measurable_supersets_limRatio (_hρ : ρ ≪ μ) {p q : ℝ≥0∞} (hpq : p < q) :
    ∃ a b, MeasurableSet a ∧ MeasurableSet b ∧
      {x | v.liminfRatio ρ.toOuterMeasure x < p} ⊆ a ∧
        {x | q < v.liminfRatio ρ.toOuterMeasure x} ⊆ b ∧ μ (a ∩ b) = 0 := by
  set N := toMeasurable μ {x | v.liminfRatio ρ.toOuterMeasure x ≠ ρ.rnDeriv μ x}
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact v.liminfRatio_ae_eq_rnDeriv ρ
  have hsub {x} (hx : x ∉ N) : v.liminfRatio ρ.toOuterMeasure x = ρ.rnDeriv μ x := by
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  refine ⟨N ∪ {x | ρ.rnDeriv μ x < p}, N ∪ {x | q < ρ.rnDeriv μ x},
    (measurableSet_toMeasurable _ _).union (measurable_rnDeriv ρ μ measurableSet_Iio),
    (measurableSet_toMeasurable _ _).union (measurable_rnDeriv ρ μ measurableSet_Ioi),
    fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · grind
  · grind
  · gconvert hN
    grind

@[deprecated "use `liminfRatio_ae_eq_rnDeriv`" (since := "2026-12-21")]
theorem aemeasurable_limRatio (_hρ : ρ ≪ μ) : AEMeasurable (v.liminfRatio ρ.toOuterMeasure) μ :=
  (measurable_rnDeriv ρ μ).aemeasurable.congr (v.liminfRatio_ae_eq_rnDeriv ρ).symm

/-- A measurable version of `v.liminfRatio ρ`. This is now defined to be `ρ.rnDeriv μ`. -/
@[deprecated "use `Measure.rnDeriv`" (since := "2026-12-21")]
noncomputable def limRatioMeas (_v : VitaliFamily μ) (_hρ : ρ ≪ μ) : X → ℝ≥0∞ :=
  ρ.rnDeriv μ

variable (hρ : ρ ≪ μ)
include hρ

set_option linter.unusedSectionVars false in
/-- If `ρ` is absolutely continuous with respect to `μ`, then for almost every `x`,
the ratio `ρ a / μ a` converges as `a` shrinks to `x` along a Vitali family for `μ`. -/
@[deprecated ae_tendsto_rnDeriv +typeChanged (since := "2026-12-21")]
theorem ae_tendsto_div :
    ∀ᵐ x ∂μ, ∃ c, Tendsto (fun a => ρ a / μ a) (v.filterAt x) (𝓝 c) := by
  filter_upwards [v.ae_tendsto_rnDeriv ρ] with x hx using ⟨_, hx⟩

set_option linter.unusedSectionVars false in
@[deprecated ae_tendsto_rnDeriv +typeChanged (since := "2026-12-21")]
theorem ae_tendsto_rnDeriv_of_absolutelyContinuous :
    ∀ᵐ x ∂μ, Tendsto (fun a => ρ a / μ a) (v.filterAt x) (𝓝 (ρ.rnDeriv μ x)) :=
  v.ae_tendsto_rnDeriv ρ

omit [SecondCountableTopology X] [BorelSpace X] [IsLocallyFiniteMeasure ρ]
  [IsLocallyFiniteMeasure μ] in
@[deprecated "use `Measure.measurable_rnDeriv`" (since := "2026-12-21")]
theorem limRatioMeas_measurable : Measurable (v.limRatioMeas hρ) :=
  measurable_rnDeriv ρ μ

@[deprecated "use `ae_tendsto_rnDeriv`" (since := "2026-12-21")]
theorem ae_tendsto_limRatioMeas :
    ∀ᵐ x ∂μ, Tendsto (fun a => ρ a / μ a) (v.filterAt x) (𝓝 (v.limRatioMeas hρ x)) :=
  v.ae_tendsto_rnDeriv ρ

omit [BorelSpace X] in
@[deprecated "use `Measure.withDensity_rnDeriv_eq`" (since := "2026-12-21")]
theorem withDensity_limRatioMeas_eq : μ.withDensity (v.limRatioMeas hρ) = ρ :=
  withDensity_rnDeriv_eq ρ μ hρ

omit [BorelSpace X] in
@[deprecated "use `Measure.setLIntegral_rnDeriv`" (since := "2026-12-21")]
theorem measure_le_mul_of_subset_limRatioMeas_lt {p : ℝ≥0∞} {s : Set X}
    (h : s ⊆ {x | v.limRatioMeas hρ x < p}) : ρ s ≤ p * μ s := by
  rw [← Measure.setLIntegral_rnDeriv hρ]
  exact setLIntegral_le_mul fun x hx ↦ (h hx).le

omit [BorelSpace X] in
@[deprecated "use `Measure.setLIntegral_rnDeriv`" (since := "2026-12-21")]
theorem mul_measure_le_of_subset_lt_limRatioMeas {q : ℝ≥0∞} {s : Set X}
    (h : s ⊆ {x | q < v.limRatioMeas hρ x}) : q * μ s ≤ ρ s := by
  rw [← Measure.setLIntegral_rnDeriv hρ, ← setLIntegral_const]
  exact setLIntegral_mono (measurable_rnDeriv ρ μ) fun x hx ↦ (h hx).le

omit [BorelSpace X] [IsLocallyFiniteMeasure μ] in
@[deprecated "use `Measure.rnDeriv_lt_top`" (since := "2026-12-21")]
theorem measure_limRatioMeas_top : μ {x | v.limRatioMeas hρ x = ∞} = 0 := by
  simpa [ae_iff, limRatioMeas, lt_top_iff_ne_top] using Measure.rnDeriv_lt_top ρ μ

omit [BorelSpace X] in
@[deprecated "use `Measure.setLIntegral_rnDeriv`" (since := "2026-12-21")]
theorem measure_limRatioMeas_zero : ρ (v.limRatioMeas hρ ⁻¹' {0}) = 0 := by
  rw [← Measure.setLIntegral_rnDeriv hρ]
  exact setLIntegral_eq_zero fun _ ↦ id

omit [BorelSpace X] in
@[deprecated "use `Measure.withDensity_rnDeriv_eq`" (since := "2026-12-20")]
theorem withDensity_le_mul {s : Set X} (_hs : MeasurableSet s) {t : ℝ≥0∞} (ht : 1 < t)
    (_ht' : t ≠ ∞) :
    μ.withDensity (v.limRatioMeas hρ) s ≤ t ^ 2 * ρ s := by
  rw [v.withDensity_limRatioMeas_eq hρ]
  exact le_mul_of_one_le_left zero_le (one_le_pow₀ ht.le)

omit [BorelSpace X] in
@[deprecated "use `Measure.withDensity_rnDeriv_eq`" (since := "2026-12-20")]
theorem le_mul_withDensity {s : Set X} (_hs : MeasurableSet s) {t : ℝ≥0∞} (ht : 1 < t)
    (_ht' : t ≠ ∞) :
    ρ s ≤ t * μ.withDensity (v.limRatioMeas hρ) s := by
  rw [v.withDensity_limRatioMeas_eq hρ]
  exact le_mul_of_one_le_left zero_le ht.le

end Deprecated
end

end VitaliFamily
