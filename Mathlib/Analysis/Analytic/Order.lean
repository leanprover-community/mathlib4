/-
Copyright (c) 2022 Vincent Beffara. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Beffara, Stefan Kebekus
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Vanishing Order of Analytic Functions

This file defines the order of vanishing of an analytic function `f` at a point `z₀`, as an element
of `ℕ∞`.

## TODO

Uniformize API between analytic and meromorphic functions
-/

@[expose] public section

open Filter Set
open scoped Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-!
## Vanishing Order at a Point: Definition and Characterization
-/

section NormedSpace
variable {f g : 𝕜 → E} {n : ℕ} {z₀ : 𝕜}

open scoped Classical in
/-- The order of vanishing of `f` at `z₀`, as an element of `ℕ∞`.

The order is defined to be `∞` if `f` is identically 0 on a neighbourhood of `z₀`, and otherwise the
unique `n` such that `f` can locally be written as `f z = (z - z₀) ^ n • g z`, where `g` is analytic
and does not vanish at `z₀`. See `AnalyticAt.analyticOrderAt_eq_top` and
`AnalyticAt.analyticOrderAt_eq_natCast` for these equivalences.

If `f` isn't analytic at `z₀`, then `analyticOrderAt f z₀` returns a junk value of `0`. -/
noncomputable def analyticOrderAt (f : 𝕜 → E) (z₀ : 𝕜) : ℕ∞ :=
  if hf : AnalyticAt 𝕜 f z₀ then
    if h : ∀ᶠ z in 𝓝 z₀, f z = 0 then ⊤
    else ↑(hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h).choose
  else 0

/-- The order of vanishing of `f` at `z₀`, as an element of `ℕ`.

The order is defined to be `0` if `f` is identically zero on a neighbourhood of `z₀`,
and is otherwise the unique `n` such that `f` can locally be written as `f z = (z - z₀) ^ n • g z`,
where `g` is analytic and does not vanish at `z₀`. See `AnalyticAt.analyticOrderAt_eq_top` and
`AnalyticAt.analyticOrderAt_eq_natCast` for these equivalences.

If `f` isn't analytic at `z₀`, then `analyticOrderNatAt f z₀` returns a junk value of `0`. -/
noncomputable def analyticOrderNatAt (f : 𝕜 → E) (z₀ : 𝕜) : ℕ := (analyticOrderAt f z₀).toNat

@[simp]
lemma analyticOrderAt_of_not_analyticAt (hf : ¬ AnalyticAt 𝕜 f z₀) : analyticOrderAt f z₀ = 0 :=
  dite_eq_right hf

@[simp]
lemma analyticOrderNatAt_of_not_analyticAt (hf : ¬ AnalyticAt 𝕜 f z₀) :
    analyticOrderNatAt f z₀ = 0 := by simp [analyticOrderNatAt, hf]

@[simp] lemma Nat.cast_analyticOrderNatAt (hf : analyticOrderAt f z₀ ≠ ⊤) :
    analyticOrderNatAt f z₀ = analyticOrderAt f z₀ := ENat.natCast_toNat hf

/-- The order of a function `f` at a `z₀` is infinity iff `f` vanishes locally around `z₀`. -/
lemma analyticOrderAt_eq_top : analyticOrderAt f z₀ = ⊤ ↔ ∀ᶠ z in 𝓝 z₀, f z = 0 where
  mp hf := by unfold analyticOrderAt at hf; split_ifs at hf with h <;> simp [*] at *
  mpr hf := by unfold analyticOrderAt; simp [hf, analyticAt_congr hf, analyticAt_const]

@[simp]
lemma analyticOrderAt_zero : analyticOrderAt (0 : 𝕜 → E) z₀ = ⊤ := by
  simp [analyticOrderAt_eq_top]

lemma eventuallyConst_iff_analyticOrderAt_sub_eq_top :
    EventuallyConst f (𝓝 z₀) ↔ analyticOrderAt (f · - f z₀) z₀ = ⊤ := by
  simpa [eventuallyConst_iff_exists_eventuallyEq, analyticOrderAt_eq_top, sub_eq_zero]
    using ⟨fun ⟨c, hc⟩ ↦ (show f z₀ = c from hc.self_of_nhds) ▸ hc, fun h ↦ ⟨_, h⟩⟩

/-- The order of an analytic function `f` at `z₀` equals a natural number `n` iff `f` can locally
be written as `f z = (z - z₀) ^ n • g z`, where `g` is analytic and does not vanish at `z₀`. -/
lemma AnalyticAt.analyticOrderAt_eq_natCast (hf : AnalyticAt 𝕜 f z₀) :
    analyticOrderAt f z₀ = n ↔
      ∃ (g : 𝕜 → E), AnalyticAt 𝕜 g z₀ ∧ g z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ n • g z := by
  unfold analyticOrderAt
  split_ifs with h
  · simp only [ENat.top_ne_natCast, false_iff]
    contrapose h
    rw [← hf.exists_eventuallyEq_pow_smul_ne_zero_iff]
    exact ⟨n, h⟩
  · rw [← hf.exists_eventuallyEq_pow_smul_ne_zero_iff] at h
    refine ⟨fun hn ↦ (WithTop.coe_inj.mp hn : h.choose = n) ▸ h.choose_spec, fun h' ↦ ?_⟩
    rw [AnalyticAt.unique_eventuallyEq_pow_smul_ne_zero h.choose_spec h']

/-- The order of an analytic function `f` at `z₀` equals a natural number `n` iff `f` can locally
be written as `f z = (z - z₀) ^ n • g z`, where `g` is analytic and does not vanish at `z₀`. -/
lemma AnalyticAt.analyticOrderNatAt_eq_iff (hf : AnalyticAt 𝕜 f z₀) (hf' : analyticOrderAt f z₀ ≠ ⊤)
    {n : ℕ} :
    analyticOrderNatAt f z₀ = n ↔
      ∃ (g : 𝕜 → E), AnalyticAt 𝕜 g z₀ ∧ g z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ n • g z := by
  simp [← Nat.cast_inj (R := ℕ∞), Nat.cast_analyticOrderNatAt hf', hf.analyticOrderAt_eq_natCast]

/-- The order of an analytic function `f` at `z₀` is finite iff `f` can locally be written as `f z =
  (z - z₀) ^ analyticOrderNatAt f z₀ • g z`, where `g` is analytic and does not vanish at `z₀`.

See `MeromorphicNFAt.order_eq_zero_iff` for an analogous statement about meromorphic functions in
normal form.
-/
lemma AnalyticAt.analyticOrderAt_ne_top (hf : AnalyticAt 𝕜 f z₀) :
    analyticOrderAt f z₀ ≠ ⊤ ↔
      ∃ (g : 𝕜 → E), AnalyticAt 𝕜 g z₀ ∧ g z₀ ≠ 0 ∧
        f =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ analyticOrderNatAt f z₀ • g z := by
  simp only [← ENat.natCast_toNat_eq_self, Eq.comm, EventuallyEq, ← hf.analyticOrderAt_eq_natCast,
    analyticOrderNatAt]

/-- An analytic function that does not vanish identically near a point is asymptotic, up to
constant factors, to the corresponding power of the local parameter. -/
lemma AnalyticAt.isTheta_pow_sub (hf : AnalyticAt 𝕜 f z₀) (hf' : analyticOrderAt f z₀ ≠ ⊤) :
    f =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ analyticOrderNatAt f z₀ := by
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.mp hf'
  have hgΘ : g =Θ[𝓝 z₀] fun _ ↦ (1 : 𝕜) := hg.continuousAt.isTheta hg0
  exact hfg.isTheta.trans <| by simpa using
    (Asymptotics.isTheta_refl (fun z ↦ (z - z₀) ^ analyticOrderNatAt f z₀) (𝓝 z₀)).smul hgΘ

lemma analyticOrderAt_eq_zero : analyticOrderAt f z₀ = 0 ↔ ¬ AnalyticAt 𝕜 f z₀ ∨ f z₀ ≠ 0 := by
  by_cases hf : AnalyticAt 𝕜 f z₀
  · rw [← ENat.natCast_zero, hf.analyticOrderAt_eq_natCast]
    constructor
    · intro ⟨g, _, _, hg⟩
      simpa [hf, hg.self_of_nhds]
    · exact fun hz ↦ ⟨f, hf, hz.resolve_left <| not_not_intro hf, by simp⟩
  · simp [hf]

lemma analyticOrderAt_ne_zero : analyticOrderAt f z₀ ≠ 0 ↔ AnalyticAt 𝕜 f z₀ ∧ f z₀ = 0 := by
  simp [analyticOrderAt_eq_zero]

/-- The order of an analytic function `f` at `z₀` is zero iff `f` does not vanish at `z₀`. -/
protected lemma AnalyticAt.analyticOrderAt_eq_zero (hf : AnalyticAt 𝕜 f z₀) :
    analyticOrderAt f z₀ = 0 ↔ f z₀ ≠ 0 := by simp [hf, analyticOrderAt_eq_zero]

/-- The order of an analytic function `f` at `z₀` is zero iff `f` does not vanish at `z₀`. -/
protected lemma AnalyticAt.analyticOrderAt_ne_zero (hf : AnalyticAt 𝕜 f z₀) :
    analyticOrderAt f z₀ ≠ 0 ↔ f z₀ = 0 := hf.analyticOrderAt_eq_zero.not_left

/-- A function vanishes at a point if its analytic order is nonzero in `ℕ∞`. -/
lemma apply_eq_zero_of_analyticOrderAt_ne_zero (hf : analyticOrderAt f z₀ ≠ 0) :
    f z₀ = 0 := by
  by_cases hf' : AnalyticAt 𝕜 f z₀ <;> simp_all [analyticOrderAt_eq_zero]

/-- A function vanishes at a point if its analytic order is nonzero when converted to ℕ. -/
lemma apply_eq_zero_of_analyticOrderNatAt_ne_zero (hf : analyticOrderNatAt f z₀ ≠ 0) :
    f z₀ = 0 := by
  by_cases hf' : AnalyticAt 𝕜 f z₀ <;> simp_all [analyticOrderNatAt, analyticOrderAt_eq_zero]

lemma analyticOrderNatAt_eq_zero :
    analyticOrderNatAt f z₀ = 0 ↔ ¬AnalyticAt 𝕜 f z₀ ∨ f z₀ ≠ 0 ∨ f =ᶠ[𝓝 z₀] 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_eq_zero, analyticOrderAt_eq_top, or_assoc,
    Filter.EventuallyEq]

protected lemma AnalyticAt.analyticOrderNatAt_eq_zero (hf : AnalyticAt 𝕜 f z₀) :
    analyticOrderNatAt f z₀ = 0 ↔ f z₀ ≠ 0 ∨ f =ᶠ[𝓝 z₀] 0 := by
  simp [analyticOrderNatAt_eq_zero, hf]

lemma analyticOrderNatAt_pos :
    0 < analyticOrderNatAt f z₀ ↔ AnalyticAt 𝕜 f z₀ ∧ f z₀ = 0 ∧ ¬f =ᶠ[𝓝 z₀] 0 := by
  simp [pos_iff_ne_zero, analyticOrderNatAt_eq_zero]

/-- Characterization of which natural numbers are `≤ hf.order`. Useful for avoiding case splits,
since it applies whether or not the order is `∞`. -/
lemma natCast_le_analyticOrderAt (hf : AnalyticAt 𝕜 f z₀) {n : ℕ} :
    n ≤ analyticOrderAt f z₀ ↔
      ∃ g, AnalyticAt 𝕜 g z₀ ∧ ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ n • g z := by
  unfold analyticOrderAt
  split_ifs with h
  · simpa using ⟨0, analyticAt_const .., by simpa⟩
  · let m := (hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h).choose
    obtain ⟨g, hg, hg_ne, hm⟩ := (hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h).choose_spec
    rw [ENat.natCast_le_natCast]
    refine ⟨fun hmn ↦ ⟨fun z ↦ (z - z₀) ^ (m - n) • g z, by fun_prop, ?_⟩, fun ⟨h, hh, hfh⟩ ↦ ?_⟩
    · filter_upwards [hm] with z hz using by rwa [← mul_smul, ← pow_add, Nat.add_sub_of_le hmn]
    · contrapose! hg_ne
      have : ContinuousAt (fun z ↦ (z - z₀) ^ (n - m) • h z) z₀ := by fun_prop
      rw [tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z₀)
        hg.continuousAt.continuousWithinAt this.continuousWithinAt ?_]
      · simp [m, Nat.sub_ne_zero_of_lt hg_ne]
      · filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds,
          hfh.filter_mono nhdsWithin_le_nhds] with z hz hf' hf''
        rw [← inv_smul_eq_iff₀ (pow_ne_zero _ <| sub_ne_zero_of_ne hz), hf'', smul_comm,
          ← mul_smul] at hf'
        rw [pow_sub₀ _ (sub_ne_zero_of_ne hz) (by lia), ← hf']

/-- If two functions agree in a neighborhood of `z₀`, then their orders at `z₀` agree. -/
lemma analyticOrderAt_congr (hfg : f =ᶠ[𝓝 z₀] g) :
    analyticOrderAt f z₀ = analyticOrderAt g z₀ := by
  by_cases hf : AnalyticAt 𝕜 f z₀
  · refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
    simp only [natCast_le_analyticOrderAt, hf, hf.congr hfg]
    congr! 3
    exact hfg.congr_left
  · rw [analyticOrderAt_of_not_analyticAt hf,
      analyticOrderAt_of_not_analyticAt fun hg ↦ hf <| hg.congr hfg.symm]

lemma HasFPowerSeriesAt.analyticOrderNatAt_eq_order {p : FormalMultilinearSeries 𝕜 𝕜 E}
    (hp : HasFPowerSeriesAt f p z₀) : analyticOrderNatAt f z₀ = p.order := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · simp [analyticOrderNatAt, analyticOrderAt_congr hp.eventually_eq_zero, ← Pi.zero_def]
  · suffices analyticOrderAt f z₀ = p.order by simp [this, analyticOrderNatAt]
    rw [AnalyticAt.analyticOrderAt_eq_natCast ⟨p, hp⟩]
    exact ⟨(dslope · z₀)^[p.order] f, AnalyticAt.iterate_dslope ⟨p, hp⟩ _ _,
      hp.iterate_dslope_fslope_ne_zero hp₀, .of_forall hp.eq_pow_order_mul_iterate_dslope⟩

lemma AnalyticAt.iterate_dslope_analyticOrderNatAt_ne_zero (h : AnalyticAt 𝕜 f z₀)
    (h₀ : ¬f =ᶠ[𝓝 z₀] 0) :
    (dslope · z₀)^[analyticOrderNatAt f z₀] f z₀ ≠ 0 := by
  rcases h with ⟨p, hp⟩
  rw [hp.analyticOrderNatAt_eq_order]
  refine hp.iterate_dslope_fslope_ne_zero ?_
  rintro rfl
  exact h₀ hp.eventually_eq_zero

variable (f z₀) in
lemma sub_pow_analyticOrderNatAt_smul_iterate_dslope (z) :
    (z - z₀) ^ analyticOrderNatAt f z₀ • (dslope · z₀) ^[analyticOrderNatAt f z₀] f z = f z := by
  rcases em (AnalyticAt 𝕜 f z₀) with ⟨p, hp⟩ | hf
  · rw [hp.analyticOrderNatAt_eq_order, hp.eq_pow_order_mul_iterate_dslope]
  · simp [analyticOrderNatAt_of_not_analyticAt hf]

@[simp]
lemma analyticWithinAt_iterate_dslope_analyticOrderNatAt_iff {s z} (hs : s ∈ 𝓝 z₀) :
    AnalyticWithinAt 𝕜 ((dslope · z₀)^[analyticOrderNatAt f z₀] f) s z ↔
      AnalyticWithinAt 𝕜 f s z := by
  rcases eq_or_ne z z₀ with rfl | hne
  · by_cases hf : AnalyticAt 𝕜 f z
    · simp [hf, hf.iterate_dslope, AnalyticAt.analyticWithinAt]
    · simp [analyticOrderNatAt_of_not_analyticAt hf]
  · conv_rhs => rw [← funext (sub_pow_analyticOrderNatAt_smul_iterate_dslope f z₀)]
    exact .symm <| analyticWithinAt_fun_smul_iff_right (AnalyticAt.analyticWithinAt <| by fun_prop)
      (by simp [sub_eq_zero, hne])

@[simp]
lemma analyticAt_iterate_dslope_analyticOrderNatAt_iff {z} :
    AnalyticAt 𝕜 ((dslope · z₀)^[analyticOrderNatAt f z₀] f) z ↔ AnalyticAt 𝕜 f z := by
  simp [← analyticWithinAt_univ]

/-- The order of a constant function is `⊤` if the constant is zero and `0` otherwise. -/
@[simp] theorem analyticOrderAt_const (z₀ : 𝕜) (e : E) [Decidable (e = 0)] :
    analyticOrderAt (fun _ ↦ e) z₀ = if e = 0 then ⊤ else 0 := by
  split_ifs with he
  · exact analyticOrderAt_eq_top.mpr (by simp [he])
  · exact analyticAt_const.analyticOrderAt_eq_natCast.mpr ⟨(fun _ ↦ e), (by fun_prop), (by simpa)⟩

@[simp] theorem analyticOrderAt_one (z₀ : 𝕜) : analyticOrderAt (fun _ ↦ (1 : 𝕜)) z₀ = 0 := by
  classical
  simp

@[simp] theorem analyticOrderNatAt_const (z₀ : 𝕜) (e : E) :
    analyticOrderNatAt (fun _ ↦ e) z₀ = 0 := by
  classical
  simp [analyticOrderNatAt, ne_or_eq e 0]

@[simp] lemma analyticOrderAt_id : analyticOrderAt (𝕜 := 𝕜) id 0 = 1 :=
  analyticAt_id.analyticOrderAt_eq_natCast.mpr ⟨fun _ ↦ 1, by fun_prop, by simp, by simp⟩

@[simp] lemma analyticOrderAt_neg : analyticOrderAt (-f) z₀ = analyticOrderAt f z₀ := by
  by_cases hf : AnalyticAt 𝕜 f z₀
  · refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
    simp only [natCast_le_analyticOrderAt, hf, hf.neg]
    exact (Equiv.neg _).exists_congr <| by simp [neg_eq_iff_eq_neg]
  · rw [analyticOrderAt_of_not_analyticAt hf,
      analyticOrderAt_of_not_analyticAt <| analyticAt_neg.not.2 hf]

/-- The order of a sum is at least the minimum of the orders of the summands. -/
theorem le_analyticOrderAt_add :
    min (analyticOrderAt f z₀) (analyticOrderAt g z₀) ≤ analyticOrderAt (f + g) z₀ := by
  by_cases hf : AnalyticAt 𝕜 f z₀
  · by_cases hg : AnalyticAt 𝕜 g z₀
    · refine ENat.forall_natCast_le_iff_le.mp fun n ↦ ?_
      simp only [le_min_iff, natCast_le_analyticOrderAt, hf, hg, hf.add hg]
      refine fun ⟨⟨F, hF, hF'⟩, ⟨G, hG, hG'⟩⟩ ↦ ⟨F + G, hF.add hG, ?_⟩
      filter_upwards [hF', hG'] with z using by simp +contextual
    · simp [*]
  · simp [*]

lemma le_analyticOrderAt_sub :
    min (analyticOrderAt f z₀) (analyticOrderAt g z₀) ≤ analyticOrderAt (f - g) z₀ := by
  simpa [sub_eq_add_neg] using le_analyticOrderAt_add (f := f) (g := -g)

lemma analyticOrderAt_add_eq_left_of_lt (hfg : analyticOrderAt f z₀ < analyticOrderAt g z₀) :
    analyticOrderAt (f + g) z₀ = analyticOrderAt f z₀ :=
  le_antisymm (by simpa [hfg.not_ge] using le_analyticOrderAt_sub (f := f + g) (g := g) (z₀ := z₀))
    (by simpa [hfg.le] using le_analyticOrderAt_add (f := f) (g := g) (z₀ := z₀))

lemma analyticOrderAt_add_eq_right_of_lt (hgf : analyticOrderAt g z₀ < analyticOrderAt f z₀) :
    analyticOrderAt (f + g) z₀ = analyticOrderAt g z₀ := by
  rw [add_comm, analyticOrderAt_add_eq_left_of_lt hgf]

/-- If two functions have unequal orders, then the order of their sum is exactly the minimum
of the orders of the summands. -/
lemma analyticOrderAt_add_of_ne (hfg : analyticOrderAt f z₀ ≠ analyticOrderAt g z₀) :
    analyticOrderAt (f + g) z₀ = min (analyticOrderAt f z₀) (analyticOrderAt g z₀) := by
  obtain hfg | hgf := hfg.lt_or_gt
  · simpa [hfg.le] using analyticOrderAt_add_eq_left_of_lt hfg
  · simpa [hgf.le] using analyticOrderAt_add_eq_right_of_lt hgf

lemma analyticOrderAt_smul_eq_top_of_left {f : 𝕜 → 𝕜} (hf : analyticOrderAt f z₀ = ⊤) :
     analyticOrderAt (f • g) z₀ = ⊤ := by
  rw [analyticOrderAt_eq_top, eventually_nhds_iff] at *
  obtain ⟨t, h₁t, h₂t, h₃t⟩ := hf
  exact ⟨t, fun y hy ↦ by simp [h₁t y hy], h₂t, h₃t⟩

lemma analyticOrderAt_smul_eq_top_of_right {f : 𝕜 → 𝕜} (hg : analyticOrderAt g z₀ = ⊤) :
    analyticOrderAt (f • g) z₀ = ⊤ := by
  rw [analyticOrderAt_eq_top, eventually_nhds_iff] at *
  obtain ⟨t, h₁t, h₂t, h₃t⟩ := hg
  exact ⟨t, fun y hy ↦ by simp [h₁t y hy], h₂t, h₃t⟩

/-- The order is additive when scalar multiplying analytic functions. -/
@[to_fun analyticOrderAt_fun_smul]
lemma analyticOrderAt_smul {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f z₀) (hg : AnalyticAt 𝕜 g z₀) :
    analyticOrderAt (f • g) z₀ = analyticOrderAt f z₀ + analyticOrderAt g z₀ := by
  -- Trivial cases: one of the functions vanishes around z₀
  by_cases hf' : analyticOrderAt f z₀ = ⊤
  · simp [analyticOrderAt_smul_eq_top_of_left, *]
  by_cases hg' : analyticOrderAt g z₀ = ⊤
  · simp [analyticOrderAt_smul_eq_top_of_right, *]
  -- Non-trivial case: both functions do not vanish around z₀
  obtain ⟨f', h₁f', h₂f', h₃f'⟩ := hf.analyticOrderAt_ne_top.1 hf'
  obtain ⟨g', h₁g', h₂g', h₃g'⟩ := hg.analyticOrderAt_ne_top.1 hg'
  rw [← Nat.cast_analyticOrderNatAt hf', ← Nat.cast_analyticOrderNatAt hg', ← ENat.natCast_add,
      (hf.smul hg).analyticOrderAt_eq_natCast]
  refine ⟨f' • g', h₁f'.smul h₁g', ?_, ?_⟩
  · simp
    tauto
  · obtain ⟨t, h₁t, h₂t, h₃t⟩ := eventually_nhds_iff.1 h₃f'
    obtain ⟨s, h₁s, h₂s, h₃s⟩ := eventually_nhds_iff.1 h₃g'
    exact eventually_nhds_iff.2
      ⟨t ∩ s, fun y hy ↦ (by simp [h₁t y hy.1, h₁s y hy.2]; module), h₂t.inter h₂s, h₃t, h₃s⟩

@[to_fun analyticOrderNatAt_fun_smul]
lemma analyticOrderNatAt_smul {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f z₀) (hf₀ : ¬f =ᶠ[𝓝 z₀] 0)
    (hg : AnalyticAt 𝕜 g z₀) (hg₀ : ¬g =ᶠ[𝓝 z₀] 0) :
    analyticOrderNatAt (f • g) z₀ = analyticOrderNatAt f z₀ + analyticOrderNatAt g z₀ := by
  unfold analyticOrderNatAt
  rw [analyticOrderAt_smul hf hg, ENat.toNat_add] <;> rwa [ne_eq, analyticOrderAt_eq_top]

@[to_fun analyticOrderAt_fun_smul_of_left_ne_zero]
lemma analyticOrderAt_smul_of_left_ne_zero {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f z₀) (hf₀ : f z₀ ≠ 0) :
    analyticOrderAt (f • g) z₀ = analyticOrderAt g z₀ := by
  by_cases hg : AnalyticAt 𝕜 g z₀
  · rw [analyticOrderAt_smul hf hg, analyticOrderAt_eq_zero.mpr (.inr hf₀), zero_add]
  · rw [analyticOrderAt_of_not_analyticAt hg, analyticOrderAt_of_not_analyticAt]
    rwa [analyticAt_iff_analytic_fun_smul hf hf₀] at hg

@[to_fun analyticOrderNatAt_fun_smul_of_left_ne_zero]
lemma analyticOrderNatAt_smul_of_left_ne_zero {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f z₀)
    (hf₀ : f z₀ ≠ 0) :
    analyticOrderNatAt (f • g) z₀ = analyticOrderNatAt g z₀ := by
  simp only [analyticOrderNatAt, analyticOrderAt_smul_of_left_ne_zero hf hf₀]


variable (f) in
/-- Given a function `f : 𝕜 → E` and a finite set `s` in its domain,
there exists a function `g : 𝕜 → E` with the following properties:

- `g` and `f` are analytic at the same set of points;
- if `f` is analytic at `x ∈ s` and `f` does not vanish in a neighborhood of `x`, then `g x ≠ 0`;
- `f x = (∏ a ∈ s, (x - a) ^ analyticOrderNatAt f a) • g x` for all `x`.

In other words, `f` can be "divided" by the product `∏ a ∈ s, (x - a) ^ analyticOrderNatAt f a`,
and the ratio is analytic at all points where `f` is analytic.

Note that this lemma does not require `f` to be analytic at the points of `s`.
This works, because `analyticOrderNatAt f a` is zero at points `a` where `f` is not analytic.

See also specialization to functions analytic on a neighborhood of a set in
`AnalyticOnNhd.exists_eq_prod_sub_pow_analyticOrderNatAt_smul`.
-/
lemma exists_eq_prod_sub_pow_analyticOrderNatAt_smul (s : Finset 𝕜) :
    ∃ g : 𝕜 → E,
      (∀ x t, ↑s ⊆ interior t → (AnalyticWithinAt 𝕜 g t x ↔ AnalyticWithinAt 𝕜 f t x)) ∧
      (∀ x ∈ s, AnalyticAt 𝕜 f x → ¬f =ᶠ[𝓝 x] 0 → g x ≠ 0) ∧
      ∀ x, f x = (∏ a ∈ s, (x - a) ^ analyticOrderNatAt f a) • g x := by
  induction s using Finset.cons_induction_on with
  | empty =>
    use f
    simp
  | cons a s has ihs =>
    simp only [Finset.forall_mem_cons, Finset.prod_cons', Finset.coe_cons, Set.insert_subset_iff,
      and_imp, mem_interior_iff_mem_nhds] at *
    rcases ihs with ⟨g, hg, hfg₀, hfg⟩
    have hfg' {x} : AnalyticAt 𝕜 g x ↔ AnalyticAt 𝕜 f x := by
      simpa only [analyticWithinAt_univ] using hg x .univ (by simp)
    refine ⟨(dslope · a)^[analyticOrderNatAt g a] g, fun x t htx hst ↦ ?_,
      ⟨fun hfa hfa₀ ↦ ?_, fun x hxs hfx hfx₀ ↦ ?_⟩, fun x ↦ ?_⟩
    · rw [← hg _ _ hst, analyticWithinAt_iterate_dslope_analyticOrderNatAt_iff htx]
    · refine (hfg'.mpr hfa).iterate_dslope_analyticOrderNatAt_ne_zero ?_
      exact fun hga₀ ↦ hfa₀ <| hga₀.mono fun x hx ↦ by simp [hfg, hx]
    · specialize hfg₀ x hxs hfx hfx₀
      rw [← sub_pow_analyticOrderNatAt_smul_iterate_dslope g a] at hfg₀
      exact right_ne_zero_of_smul hfg₀
    · have hord : analyticOrderNatAt f a = analyticOrderNatAt g a := by
        rw [funext hfg, analyticOrderNatAt_fun_smul_of_left_ne_zero]
        · fun_prop
        · simp [Finset.prod_eq_zero_iff, sub_eq_zero, has]
      rw [hfg, mul_comm, mul_smul, hord, sub_pow_analyticOrderNatAt_smul_iterate_dslope]

/-- If `f` is analytic on a neighborhood of `s`,
and `t ⊆ s` is a finite set such that `f` does not vanish on any neighborhood of `x ∈ t`,
then there exists `g` analytic on a neighborhood of `s` such that `g x ≠ 0` for all `x ∈ t`
and `f x = (∏ a ∈ t, (x - a) ^ analyticOrderNatAt f a) • g x` for all `x`.

See also a more general but less convenient `exists_eq_prod_sub_pow_analyticOrderNatAt_smul`.
-/
protected lemma AnalyticOnNhd.exists_eq_prod_sub_pow_analyticOrderNatAt_smul {s : Set 𝕜}
    (hs : AnalyticOnNhd 𝕜 f s) {t : Finset 𝕜} (ht : ↑t ⊆ s) (hft : ∀ x ∈ t, ¬f =ᶠ[𝓝 x] 0) :
    ∃ g : 𝕜 → E, AnalyticOnNhd 𝕜 g s ∧ (∀ x ∈ t, g x ≠ 0) ∧
      ∀ x, f x = (∏ a ∈ t, (x - a) ^ analyticOrderNatAt f a) • g x := by
  obtain ⟨g, hag, hg₀, hfg⟩ := exists_eq_prod_sub_pow_analyticOrderNatAt_smul f t
  refine ⟨g, fun x hx ↦ ?_, fun x hx ↦ hg₀ x hx (hs _ <| ht hx) (hft _ hx), hfg⟩
  rw [← analyticWithinAt_univ, hag _ _ (by simp), analyticWithinAt_univ]
  exact hs x hx

@[to_fun analyticOrderAt_fun_smul_const]
lemma analyticOrderAt_smul_const {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f z₀) (e : E) [Decidable (e = 0)] :
    analyticOrderAt (f • fun _ ↦ e) z₀ = if e = 0 then ⊤ else analyticOrderAt f z₀ := by
  rw [analyticOrderAt_smul hf (by fun_prop), analyticOrderAt_const]
  split_ifs with he <;> simp

theorem AnalyticAt.analyticOrderAt_deriv_add_one {x : 𝕜} (hf : AnalyticAt 𝕜 f x)
    [CompleteSpace E] [CharZero 𝕜] :
    analyticOrderAt (deriv f) x + 1 = analyticOrderAt (f · - f x) x := by
  generalize h : analyticOrderAt (f · - f x) x = r
  cases r with
  | top =>
    suffices analyticOrderAt (deriv f) x = ⊤ by simp_all
    simp only [analyticOrderAt_eq_top, sub_eq_zero] at h ⊢
    obtain ⟨U, hUf, hUo, hUx⟩ := eventually_nhds_iff.mp h
    filter_upwards [hUo.mem_nhds hUx] with y hy
    simp [(eventuallyEq_of_mem (hUo.mem_nhds hy) hUf).deriv_eq]
  | coe r =>
    have hrne : r ≠ 0 := by
      intro hr
      rw [hr, ENat.natCast_zero, AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)] at h
      grind
    obtain ⟨s, rfl⟩ := Nat.exists_add_one_eq.mpr (Nat.pos_of_ne_zero hrne)
    rw [Nat.cast_succ]
    congr 1
    rw [analyticOrderAt_eq_natCast (by fun_prop)] at h
    obtain ⟨F, hFa, hFne, hfF⟩ := h
    simp only [sub_eq_iff_eq_add] at hfF
    obtain ⟨U, hUf, hUo, hUx⟩ := eventually_nhds_iff.mp (hfF.and hFa.eventually_analyticAt)
    have : ∀ y ∈ U, deriv f y =
        (y - x) ^ (s + 1) • deriv F y + (s + 1) • (y - x) ^ s • F y := by
      intro y hy
      rw [EventuallyEq.deriv_eq (eventually_of_mem (hUo.mem_nhds hy) (fun u hu ↦ (hUf u hu).1)),
        deriv_add_const, deriv_fun_smul (by fun_prop) (hUf y hy).2.differentiableAt]
      simp [mul_smul, add_smul, Nat.cast_smul_eq_nsmul]
    rw [analyticOrderAt_congr (eventually_of_mem (hUo.mem_nhds hUx) this)]
    have : analyticOrderAt (fun y ↦ (s + 1) • (y - x) ^ s • F y) x = s := by
      rw [analyticOrderAt_eq_natCast]
      · refine ⟨fun z ↦ (↑(s + 1) : 𝕜) • F z, hFa.fun_const_smul, ?_, .of_forall fun y ↦ ?_⟩
        · simpa using ⟨by norm_cast, hFne⟩
        · simpa only [Nat.cast_smul_eq_nsmul] using smul_comm ..
      · simp_rw [← Nat.cast_smul_eq_nsmul 𝕜]
        fun_prop
    rwa [← Pi.add_def, analyticOrderAt_add_eq_right_of_lt]
    rw [this, ← ENat.add_one_le_iff (ENat.natCast_ne_top _), ← Nat.cast_add_one,
      natCast_le_analyticOrderAt (by fun_prop)]
    exact ⟨deriv F, hFa.deriv, by simp⟩

theorem AnalyticAt.analyticOrderAt_sub_eq_one_of_deriv_ne_zero {x : 𝕜} (hf : AnalyticAt 𝕜 f x)
    (hf' : deriv f x ≠ 0) : analyticOrderAt (f · - f x) x = 1 := by
  generalize h : analyticOrderAt (f · - f x) x = r
  cases r with
  | top =>
    simp_rw [analyticOrderAt_eq_top, sub_eq_zero] at h
    refine (hf' ?_).elim
    rw [EventuallyEq.deriv_eq h, deriv_const]
  | coe r =>
    norm_cast
    obtain ⟨F, hFa, hFne, hfF⟩ := (analyticOrderAt_eq_natCast (by fun_prop)).mp h
    apply eq_of_ge_of_le
    · by_contra! hr
      have := hfF.self_of_nhds
      simp_all
    · contrapose! hf'
      simp_rw [sub_eq_iff_eq_add] at hfF
      rw [EventuallyEq.deriv_eq hfF, deriv_add_const, deriv_fun_smul (by fun_prop) (by fun_prop),
        deriv_fun_pow (by fun_prop), sub_self, zero_pow (by lia), zero_pow (by lia),
        mul_zero, zero_mul, zero_smul, zero_smul, add_zero]

/-- At a zero with nonvanishing derivative, the analytic order is 1.
This is a variant of `analyticOrderAt_sub_eq_one_of_deriv_ne_zero` with `f z₀ = 0`
replacing the subtraction. -/
theorem AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero {x : 𝕜}
    (hf : AnalyticAt 𝕜 f x) (hfx : f x = 0) (hf' : deriv f x ≠ 0) :
    analyticOrderAt f x = 1 := by
  simpa [hfx] using hf.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hf'

lemma natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero [CharZero 𝕜] [CompleteSpace E]
    (hf : AnalyticAt 𝕜 f z₀) :
    n ≤ analyticOrderAt f z₀ ↔ ∀ i < n, iteratedDeriv i f z₀ = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n IH =>
    by_cases hfz : f z₀ = 0; swap
    · simpa [analyticOrderAt_eq_zero.mpr (.inr hfz)] using ⟨0, by simp, by simpa⟩
    have : analyticOrderAt (deriv f) z₀ + 1 = analyticOrderAt f z₀ := by
      simpa [hfz] using hf.analyticOrderAt_deriv_add_one
    simp [← this, IH hf.deriv, iteratedDeriv_succ',
      -Order.lt_add_one_iff, Nat.forall_lt_succ_left, hfz]

lemma analyticOrderAt_deriv_of_pos {𝕜 : Type*} {E : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 → E} {z₀ : 𝕜}
    (hf : AnalyticAt 𝕜 f z₀) {n : ℕ} (horder : analyticOrderAt f z₀ = n + 1) :
    analyticOrderAt (deriv f) z₀ = n := by
  have ⟨g, hg, hg₀, hfg⟩ := (AnalyticAt.analyticOrderAt_eq_natCast hf).1 horder
  have hz₀ : f z₀ = 0 := by
    simpa [sub_self, zero_pow, zero_smul] using Filter.Eventually.self_of_nhds hfg
  simpa [hz₀, sub_zero, horder] using hf.analyticOrderAt_deriv_add_one

lemma analyticOrderAt_iterated_deriv {𝕜 : Type*} {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 → E} {z₀ : 𝕜}
    {k n : ℕ} [CharZero 𝕜] :
    n = analyticOrderAt f z₀ → k ≤ n → analyticOrderAt (deriv^[k] f) z₀ = (n - k : ℕ) := by
  induction k generalizing n with
  | zero => exact fun Hn Hk ↦ Hn.symm
  | succ n' hk =>
    intro Hn Hk
    have hf : AnalyticAt 𝕜 f z₀ := by
      by_contra h
      have h0 : (n : ℕ∞) = 0 := Hn.trans (analyticOrderAt_eq_zero.mpr (.inl h))
      norm_cast at h0
      lia
    rw [Function.iterate_succ']
    have horder : analyticOrderAt (deriv^[n'] f) z₀ = (n - n'.succ) + 1 := by
      refine (hk Hn (by lia)).trans ?_
      have : (n - n'.succ) + 1 = n - n' := by grind
      rw [← this]
      simp
    simpa using (analyticOrderAt_deriv_of_pos (hf := AnalyticAt.iterated_deriv hf n')
      (n := n - n'.succ) horder)

attribute [local simp] Nat.factorial_ne_zero in
/-- A version of **Taylor's theorem** for analytic functions in one variable, with the error
term of the form `z ^ n` times a function analytic at 0.

(See `AnalyticAt.exists_eq_sum_add_pow_mul` for a version asserting global equality rather than
just on a neighbourhood of 0.) -/
lemma AnalyticAt.exists_eventuallyEq_sum_add_pow_mul [CharZero 𝕜] [CompleteSpace E]
    {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f 0) (n : ℕ) :
    ∃ F : 𝕜 → E, AnalyticAt 𝕜 F 0 ∧ ∀ᶠ z in 𝓝 0,
      f z = (∑ i ∈ .range n, (z ^ i / i.factorial) • iteratedDeriv i f 0) + z ^ n • F z := by
  simp only [← sub_eq_iff_eq_add']
  have : AnalyticAt 𝕜
      (fun z : 𝕜 ↦ ∑ i ∈ .range n, (z ^ i / i.factorial) • iteratedDeriv i f 0) 0 := by
    refine Finset.analyticAt_fun_sum _ fun i hi ↦ ?_
    fun_prop
  convert! (natCast_le_analyticOrderAt (hf.fun_sub this)).mp ?_
  · simp
  · rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.fun_sub this)]
    intro i hi
    rw [iteratedDeriv_fun_sub (AnalyticAt.contDiffAt <| by fun_prop) this.contDiffAt]
    simp (disch := fun_prop) only [iteratedDeriv_fun_sum, iteratedDeriv_smul_const,
      iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
    simp [ite_div, Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr hi)]

attribute [local simp] Nat.factorial_ne_zero in
/-- A version of **Taylor's theorem** for analytic functions in one variable, with the error
term of the form `z ^ n` times a function analytic at 0.

(See `AnalyticAt.exists_eventuallyEq_sum_add_pow_mul` for a version asserting equality on a
neighbourhood of `0` rather than globally.) -/
lemma AnalyticAt.exists_eq_sum_add_pow_mul [CharZero 𝕜] [CompleteSpace E]
    {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f 0) (n : ℕ) :
    ∃ F : 𝕜 → E, AnalyticAt 𝕜 F 0 ∧ ∀ z,
      f z = (∑ i ∈ .range n, (z ^ i / i.factorial) • iteratedDeriv i f 0) + z ^ n • F z := by
  classical
  obtain ⟨F, hFa, hF⟩ := hf.exists_eventuallyEq_sum_add_pow_mul n
  obtain ⟨U, hU0, hU'⟩ := by rwa [eventually_iff_exists_mem] at hF
  refine ⟨fun z ↦ if z ∈ U then F z else (z ^ n)⁻¹ • (f z
      - (∑ i ∈ .range n, (z ^ i / i.factorial) • iteratedDeriv i f 0)), ?_, fun z ↦ ?_⟩
  · exact hFa.congr (by filter_upwards [hU0] using by simp +contextual)
  · by_cases hz : z ∈ U
    · simpa [hz] using hU' z hz
    · simp only [ite_eq_right hz]
      rw [smul_inv_smul₀]
      · module
      · contrapose hz
        exact (pow_eq_zero_iff'.mp hz).1 ▸ mem_of_mem_nhds hU0

variable [CharZero 𝕜] [CompleteSpace E] {z₀ : 𝕜} {f : 𝕜 → E}
  (hf : AnalyticAt 𝕜 f z₀) (hzero : f z₀ = 0)

include hf hzero

/-- If an analytic function `f` vanishes at `z₀`, then the analytic order of its derivative
at `z₀` is at least `n` if and only if the analytic order of `f` at `z₀` is at least `n + 1`. -/
lemma analyticOrderAt_deriv_ge_iff {n : ℕ} :
    n ≤ analyticOrderAt (deriv f) z₀ ↔ n + 1 ≤ analyticOrderAt f z₀ := by
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf.deriv,
    ← Nat.cast_add_one, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  simp only [← iteratedDeriv_succ']
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ h (k + 1) <| by lia⟩
  cases k with
  | zero => simpa
  | succ k => exact h k <| by lia

/-- The derivative of an analytic function `f` has infinite analytic order at a zero `z₀` if and
only if `f` has infinite analytic order at `z₀`. -/
lemma analyticOrderAt_deriv_eq_top_iff_of_eq_zero :
    analyticOrderAt (deriv f) z₀ = ⊤ ↔ analyticOrderAt f z₀ = ⊤ := by
  simp_rw [ENat.eq_top_iff_forall_ge, analyticOrderAt_deriv_ge_iff hf hzero]
  exact ⟨fun h m ↦ le_self_add.trans (h m), fun h m ↦ h (m + 1)⟩

/-- If an analytic function `f` vanishes at `z₀`, then its derivative has finite analytic order `n`
at `z₀` if and only if `f` has analytic order `n + 1` at `z₀`. -/
lemma analyticOrderAt_deriv_eq_iff {n : ℕ} :
    analyticOrderAt f z₀ = n + 1 ↔ analyticOrderAt (deriv f) z₀ = n := by
  have H {m : ℕ} {n : ℕ∞} : n = m ↔ m ≤ n ∧ ¬ m + 1 ≤ n := by
    cases n with | top => simp | coe _ => norm_cast; lia
  rw [← Nat.cast_add_one n, H, H, analyticOrderAt_deriv_ge_iff hf hzero, ← Nat.cast_add_one n,
    analyticOrderAt_deriv_ge_iff hf hzero]

omit hzero in
/-- An analytic function `f` has finite analytic order `n` at `z₀` if and only if its first
`n` iterated derivatives (including `f` itself) vanish at `z₀` and the `n`-th iterated derivative is
non-zero. -/
lemma analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero {n : ℕ} :
    analyticOrderAt f z₀ = n ↔ (∀ k < n, iteratedDeriv k f z₀ = 0) ∧ iteratedDeriv n f z₀ ≠ 0 := by
  induction n generalizing f with
  | zero => simp [hf.analyticOrderAt_eq_zero]
  | succ n IH =>
    specialize IH hf.deriv
    simp_rw [← iteratedDeriv_succ'] at IH
    refine ⟨fun ho ↦ ?_, fun ⟨hz, hnz⟩ ↦ ?_⟩
    · have ⟨h_zero, h_nz⟩ := IH.mp (analyticOrderAt_deriv_of_pos hf ho)
      refine ⟨fun k hk ↦ ?_, h_nz⟩
      match k with
      | 0 => rw [iteratedDeriv_zero, ← hf.analyticOrderAt_ne_zero, ho, Nat.cast_add_one]
             exact Nat.cast_add_one_ne_zero _
      | k + 1 => exact h_zero k (by lia)
    · exact (analyticOrderAt_deriv_eq_iff hf <| by simpa using hz 0 (by lia)).mpr <|
        IH.mpr ⟨fun j _ ↦ hz (j + 1) (by lia), hnz⟩

end NormedSpace

/-!
## Vanishing Order at a Point: Elementary Computations
-/

/-- Simplifier lemma for the order of a centered monomial -/
@[simp]
lemma analyticOrderAt_centeredMonomial {z₀ : 𝕜} {n : ℕ} :
    analyticOrderAt ((· - z₀) ^ n) z₀ = n := by
  rw [AnalyticAt.analyticOrderAt_eq_natCast (by fun_prop)]
  exact ⟨1, by simp [Pi.one_def, analyticAt_const]⟩

/-- The analytic order of the function `(· - c)` at `x` is one if `x = c`. -/
@[simp] theorem analyticOrderAt_id_sub_const_self {c : 𝕜} :
    analyticOrderAt (· - c) c = 1 := by
  have := analyticOrderAt_centeredMonomial (n := 1) (z₀ := c)
  simp_all [pow_one]

/-- The analytic order of the function `(· - c)` at `x` is zero if `x ≠ c`. -/
@[simp] theorem analyticOrderAt_id_sub_const_of_ne {c x : 𝕜} (h : x ≠ c) :
    analyticOrderAt (· - c) x = 0 := by
  apply analyticOrderAt_eq_zero.2
  grind

section NontriviallyNormedField
variable {f g : 𝕜 → 𝕜} {z₀ : 𝕜}

lemma analyticOrderAt_mul_eq_top_of_left (hf : analyticOrderAt f z₀ = ⊤) :
    analyticOrderAt (f * g) z₀ = ⊤ := analyticOrderAt_smul_eq_top_of_left hf

lemma analyticOrderAt_mul_eq_top_of_right (hg : analyticOrderAt g z₀ = ⊤) :
    analyticOrderAt (f * g) z₀ = ⊤ := analyticOrderAt_smul_eq_top_of_right hg

/-- The order is additive when multiplying analytic functions. -/
@[to_fun analyticOrderAt_fun_mul]
theorem analyticOrderAt_mul (hf : AnalyticAt 𝕜 f z₀) (hg : AnalyticAt 𝕜 g z₀) :
    analyticOrderAt (f * g) z₀ = analyticOrderAt f z₀ + analyticOrderAt g z₀ :=
  analyticOrderAt_smul hf hg

@[to_fun analyticOrderAt_fun_mul_const]
theorem analyticOrderAt_mul_const (hf : AnalyticAt 𝕜 f z₀) (e : 𝕜) [Decidable (e = 0)] :
    analyticOrderAt (f * (fun _ ↦ e)) z₀ = if e = 0 then ⊤ else analyticOrderAt f z₀ :=
  analyticOrderAt_smul_const hf e

@[to_fun analyticOrderAt_fun_const_mul]
theorem analyticOrderAt_const_mul (hf : AnalyticAt 𝕜 f z₀) (e : 𝕜) [Decidable (e = 0)] :
    analyticOrderAt ((fun _ ↦ e) * f) z₀ = if e = 0 then ⊤ else analyticOrderAt f z₀ := by
  rw [mul_comm]
  exact analyticOrderAt_mul_const hf e

/-- The order is additive when multiplying analytic functions. -/
@[to_fun analyticOrderNatAt_fun_mul]
theorem analyticOrderNatAt_mul (hf : AnalyticAt 𝕜 f z₀) (hg : AnalyticAt 𝕜 g z₀)
    (hf' : analyticOrderAt f z₀ ≠ ⊤) (hg' : analyticOrderAt g z₀ ≠ ⊤) :
    analyticOrderNatAt (f * g) z₀ = analyticOrderNatAt f z₀ + analyticOrderNatAt g z₀ := by
  simp [analyticOrderNatAt, analyticOrderAt_mul, ENat.toNat_add, *]

@[to_fun analyticOrderNatAt_fun_mul_const]
theorem analyticOrderNatAt_mul_const (hf : AnalyticAt 𝕜 f z₀) {e : 𝕜} (he : e ≠ 0) :
    analyticOrderNatAt (f * fun _ ↦ e) z₀ = analyticOrderNatAt f z₀ := by
  classical
  simp [analyticOrderNatAt, analyticOrderAt_mul_const hf, he]

@[to_fun analyticOrderNatAt_fun_const_mul]
theorem analyticOrderNatAt_const_mul (hf : AnalyticAt 𝕜 f z₀) {e : 𝕜} (he : e ≠ 0) :
    analyticOrderNatAt ((fun _ ↦ e) * f) z₀ = analyticOrderNatAt f z₀ := by
  rw [mul_comm]
  exact analyticOrderNatAt_mul_const hf he

/-- The order multiplies by `n` when taking an analytic function to its `n`th power. -/
@[to_fun analyticOrderAt_fun_pow]
theorem analyticOrderAt_pow (hf : AnalyticAt 𝕜 f z₀) :
    ∀ n, analyticOrderAt (f ^ n) z₀ = n • analyticOrderAt f z₀
  | 0 => by simp [analyticOrderAt_eq_zero]
  | n + 1 => by simp [add_mul, pow_add, analyticOrderAt_mul (hf.pow n), analyticOrderAt_pow, hf]

/-- The order multiplies by `n` when taking an analytic function to its `n`th power. -/
@[to_fun analyticOrderNatAt_fun_pow]
theorem analyticOrderNatAt_pow (hf : AnalyticAt 𝕜 f z₀) (n : ℕ) :
    analyticOrderNatAt (f ^ n) z₀ = n • analyticOrderNatAt f z₀ := by
  simp [analyticOrderNatAt, analyticOrderAt_pow, hf]

end NontriviallyNormedField

section comp

/-!
## Vanishing Order at a Point: Composition
-/
variable {f : 𝕜 → E} {g : 𝕜 → 𝕜} {z₀ : 𝕜}

/-- Analytic order of a composition of analytic functions. -/
lemma AnalyticAt.analyticOrderAt_comp (hf : AnalyticAt 𝕜 f (g z₀)) (hg : AnalyticAt 𝕜 g z₀) :
    analyticOrderAt (f ∘ g) z₀ = analyticOrderAt f (g z₀) * analyticOrderAt (g · - g z₀) z₀ := by
  by_cases hg_nc : EventuallyConst g (𝓝 z₀)
  · -- If `g` is eventually constant, both sides are either `⊤` or `0`.
    have := hg_nc.comp f
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top] at hg_nc this
    rw [hg_nc]
    by_cases hf' : f (g z₀) = 0
    · simpa [hf', show analyticOrderAt f (g z₀) ≠ 0 by grind [analyticOrderAt_ne_zero]]
    · rw [show analyticOrderAt f (g z₀) = 0 from ?_, zero_mul] <;>
      grind [hf.comp hg, AnalyticAt.analyticOrderAt_eq_zero]
  by_cases hf' : analyticOrderAt f (g z₀) = ⊤
  · -- If `f` is eventually constant but `g` is not, we have `⊤ = ⊤ * (non-zero thing)`
    rw [hf', analyticOrderAt_eq_top.mpr
      (EventuallyEq.comp_tendsto (analyticOrderAt_eq_top.mp hf') hg.continuousAt), ENat.top_mul]
    rw [AnalyticAt.analyticOrderAt_ne_zero (by fun_prop), sub_eq_zero]
  · -- The interesting case: both orders are finite. First unpack the data:
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top] at hg_nc
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hf'
    obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp hg_nc
    rw [← hr, ← hs, ← ENat.natCast_mul, (hf.comp hg).analyticOrderAt_eq_natCast]
    rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hr
    rcases hr with ⟨F, hFa, hFne, hfF⟩
    rw [Eq.comm, AnalyticAt.analyticOrderAt_eq_natCast (by fun_prop)] at hs
    rcases hs with ⟨G, hGa, hGne, hgG⟩
    -- Now write `f ∘ g` locally as the product of `(z - z₀) ^ (r * s)` and the
    -- non-vanishing analytic function `fun z ↦ (G z) ^ r • F (g z)`.
    refine ⟨fun z ↦ (G z) ^ r • F (g z), by fun_prop, by aesop, ?_⟩
    filter_upwards [EventuallyEq.comp_tendsto hfF hg.continuousAt, hgG] with z hfz hgz
    simp only [hfz, Function.comp_def, hgz, smul_eq_mul, mul_pow, mul_smul, mul_comm r s, pow_mul]

/-- If `g` is analytic at `x`, and `g' x ≠ 0`, then the analytic order of
`f ∘ g` at `x` is the analytic order of `f` at `g x` (even if `f` is not analytic). -/
lemma analyticOrderAt_comp_of_deriv_ne_zero (hg : AnalyticAt 𝕜 g z₀) (hg' : deriv g z₀ ≠ 0)
    [CompleteSpace 𝕜] [CharZero 𝕜] :
    analyticOrderAt (f ∘ g) z₀ = analyticOrderAt f (g z₀) := by
  by_cases hf : AnalyticAt 𝕜 f (g z₀)
  · simp [hf.analyticOrderAt_comp hg, hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hg']
  · rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt]
    rwa [analyticAt_comp_iff_of_deriv_ne_zero hg hg']

end comp

/-!
## Level Sets of the Order Function
-/

namespace AnalyticOnNhd

variable {U : Set 𝕜} {f : 𝕜 → E}

/-- The set where an analytic function has infinite order is clopen in its domain of analyticity. -/
theorem isClopen_setOfPred_analyticOrderAt_eq_top (hf : AnalyticOnNhd 𝕜 f U) :
    IsClopen {u : U | analyticOrderAt f u = ⊤} := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    rcases (hf z.val z.property).eventually_eq_zero_or_eventually_ne_zero with h | h
    · -- Case: f is locally zero in a punctured neighborhood of z
      rw [← analyticOrderAt_eq_top] at h
      tauto
    · -- Case: f is locally nonzero in a punctured neighborhood of z
      obtain ⟨t', h₁t', h₂t', h₃t'⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
      use Subtype.val ⁻¹' t'
      constructor
      · intro w hw
        push _ ∈ _
        by_cases h₁w : w = z
        · rwa [h₁w]
        · rw [(hf _ w.property).analyticOrderAt_eq_zero.2
            ((h₁t' w hw) (Subtype.coe_ne_coe.mpr h₁w))]
          exact ENat.zero_ne_top
      · exact ⟨isOpen_induced h₂t', h₃t'⟩
  · apply isOpen_iff_forall_mem_open.mpr
    intro z hz
    conv =>
      arg 1; intro; left; right; arg 1; intro
      rw [analyticOrderAt_eq_top, eventually_nhds_iff]
    simp only [mem_ofPred_eq] at hz
    rw [analyticOrderAt_eq_top, eventually_nhds_iff] at hz
    obtain ⟨t', h₁t', h₂t', h₃t'⟩ := hz
    use Subtype.val ⁻¹' t'
    simp only [isOpen_induced h₂t', mem_preimage, h₃t', and_self, and_true]
    grind

@[deprecated (since := "2026-07-09")]
alias isClopen_setOf_analyticOrderAt_eq_top := isClopen_setOfPred_analyticOrderAt_eq_top

/-- On a connected set, there exists a point where a meromorphic function `f` has finite order iff
`f` has finite order at every point. -/
theorem exists_analyticOrderAt_ne_top_iff_forall (hf : AnalyticOnNhd 𝕜 f U) (hU : IsConnected U) :
    (∃ u : U, analyticOrderAt f u ≠ ⊤) ↔ (∀ u : U, analyticOrderAt f u ≠ ⊤) := by
  have : ConnectedSpace U := Subtype.connectedSpace hU
  obtain ⟨v⟩ : Nonempty U := inferInstance
  suffices (∀ (u : U), analyticOrderAt f u ≠ ⊤) ∨ ∀ (u : U), analyticOrderAt f u = ⊤ by tauto
  simpa [Set.eq_empty_iff_forall_notMem, Set.eq_univ_iff_forall] using
      isClopen_iff.1 hf.isClopen_setOfPred_analyticOrderAt_eq_top

/-- On a preconnected set, a meromorphic function has finite order at one point if it has finite
order at another point. -/
theorem analyticOrderAt_ne_top_of_isPreconnected {x y : 𝕜} (hf : AnalyticOnNhd 𝕜 f U)
    (hU : IsPreconnected U) (h₁x : x ∈ U) (hy : y ∈ U) (h₂x : analyticOrderAt f x ≠ ⊤) :
    analyticOrderAt f y ≠ ⊤ :=
  (hf.exists_analyticOrderAt_ne_top_iff_forall ⟨nonempty_of_mem h₁x, hU⟩).1 (by use ⟨x, h₁x⟩)
    ⟨y, hy⟩

/-- The set where an analytic function has zero or infinite order is discrete within its domain of
analyticity. -/
theorem codiscrete_setOfPred_analyticOrderAt_eq_zero_or_top (hf : AnalyticOnNhd 𝕜 f U) :
    {u : U | analyticOrderAt f u = 0 ∨ analyticOrderAt f u = ⊤} ∈ Filter.codiscrete U := by
  simp_rw [mem_codiscrete_subtype_iff_mem_codiscreteWithin, mem_codiscreteWithin,
    disjoint_principal_right]
  intro x hx
  rcases (hf x hx).eventually_eq_zero_or_eventually_ne_zero with h₁f | h₁f
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds h₁f.eventually_nhds] with a ha
    simp [analyticOrderAt_eq_top, ha]
  · filter_upwards [h₁f] with a ha
    simp +contextual [(hf a _).analyticOrderAt_eq_zero, ha]

@[deprecated (since := "2026-07-09")]
alias codiscrete_setOf_analyticOrderAt_eq_zero_or_top :=
  codiscrete_setOfPred_analyticOrderAt_eq_zero_or_top

/--
The set where an analytic function has zero or infinite order is discrete within its domain of
analyticity.
-/
theorem codiscreteWithin_setOfPred_analyticOrderAt_eq_zero_or_top (hf : AnalyticOnNhd 𝕜 f U) :
    {u : 𝕜 | analyticOrderAt f u = 0 ∨ analyticOrderAt f u = ⊤} ∈ codiscreteWithin U := by
  filter_upwards [mem_codiscrete_subtype_iff_mem_codiscreteWithin.mp <|
    codiscrete_setOfPred_analyticOrderAt_eq_zero_or_top hf]
  simp +contextual

@[deprecated (since := "2026-07-09")]
alias codiscreteWithin_setOf_analyticOrderAt_eq_zero_or_top :=
  codiscreteWithin_setOfPred_analyticOrderAt_eq_zero_or_top

/--
If an analytic function `f` is not constantly zero on a connected set `U`, then its set of zeros is
codiscrete within `U`.

See `AnalyticOnNhd.preimage_mem_codiscreteWithin` for a more general statement in preimages of
codiscrete sets.
-/
theorem preimage_zero_mem_codiscreteWithin {x : 𝕜} (h₁f : AnalyticOnNhd 𝕜 f U) (h₂f : f x ≠ 0)
    (hx : x ∈ U) (hU : IsConnected U) :
    f ⁻¹' {0}ᶜ ∈ codiscreteWithin U := by
  rcases h₁f.eqOn_zero_or_eventually_ne_zero_of_preconnected hU.isPreconnected with hzero | hne
  · exact (h₂f (hzero hx)).elim
  · exact hne

/--
If an analytic function `f` is not constantly zero on `𝕜`, then its set of zeros is codiscrete.

See `AnalyticOnNhd.preimage_mem_codiscreteWithin` for a more general statement in preimages of
codiscrete sets.
-/
theorem preimage_zero_mem_codiscrete [ConnectedSpace 𝕜] {x : 𝕜} (hf : AnalyticOnNhd 𝕜 f Set.univ)
    (hx : f x ≠ 0) :
    f ⁻¹' {0}ᶜ ∈ codiscrete 𝕜 :=
  hf.preimage_zero_mem_codiscreteWithin hx trivial isConnected_univ

lemma analyticOrderAt_eq_top_iff_eq_zero [PreconnectedSpace 𝕜] {f : 𝕜 → E} (z : 𝕜)
    (hf : ∀ z₀, AnalyticAt 𝕜 f z₀) : analyticOrderAt f z = ⊤ ↔ f = 0 := by
  refine analyticOrderAt_eq_top.trans ⟨fun h ↦ eqOn_univ .. |>.mp ?_, by simp +contextual⟩
  apply eqOn_zero_of_preconnected_of_frequently_eq_zero (fun z _ ↦ hf z) isPreconnected_univ trivial
  exact hf z |>.frequently_eq_iff_eventually_eq analyticAt_const |>.mpr h

lemma _root_.IsOpen.forall_analyticOrderAt_eq_top_iff_eqOn_zero {s : Set 𝕜} (hs : IsOpen s)
    (f : 𝕜 → E) : (∀ z ∈ s, analyticOrderAt f z = ⊤) ↔ EqOn f 0 s := by
  refine ⟨(EventuallyEq.eq_of_nhds <| analyticOrderAt_eq_top.mp <| · · ·), fun hzero z hz ↦ ?_⟩
  apply analyticOrderAt_eq_top.mpr
  filter_upwards [hs.mem_nhds hz]
  exact fun _ ↦ hzero.eq_of_mem

/-- Consider a function `f` that is analytic on a neighborhood of a preconnected set `U`
with compact closure and is continuous on the closure of `U`.
If `f` does not vanish identically on `U`, and is never zero on `closure U \ U`,
then `f` has finitely many zeros in `U`. -/
theorem finite_setOfPred_mem_and_eq_zero_of_isCompact_closure (hfU : AnalyticOnNhd 𝕜 f U)
    (hcont : ContinuousOn f (closure U)) (hU_comp : IsCompact (closure U))
    (hU_conn : IsPreconnected U) (hf₀ : ¬EqOn f 0 U) (hcl : ∀ x ∈ closure U \ U, f x ≠ 0) :
    {x ∈ U | f x = 0}.Finite := by
  by_contra! hinf
  rcases hinf.exists_accPt_of_subset_isCompact hU_comp (fun x hx ↦ subset_closure hx.1)
    with ⟨z₀, hz₀_mem, hacc⟩
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hacc
  have hfz₀ : f z₀ = 0 := by
    refine hcont z₀ hz₀_mem |>.mono ?_ |>.eq_const_of_mem_closure hacc ?_
    · exact fun x hx ↦ subset_closure hx.1.1
    · exact fun x hx ↦ hx.1.2
  by_cases hz₀_mem' : z₀ ∈ U
  · refine hf₀ <| hfU.eqOn_zero_of_preconnected_of_mem_closure hU_conn hz₀_mem' ?_
    exact closure_mono (by gcongr; apply And.right) hacc
  · exact hcl z₀ ⟨hz₀_mem, hz₀_mem'⟩ hfz₀

/-- Consider a function `f` that is analytic on a neighborhood of a compact preconnected set `U`,
and `f` does not vanish identically on `U`.
Then `f` has finitely many zeros in `U`, `Set.Finite` version. -/
theorem finite_setOfPred_mem_and_eq_zero (hfU : AnalyticOnNhd 𝕜 f U) (hU_comp : IsCompact U)
    (hU_conn : IsPreconnected U) (hf₀ : ¬EqOn f 0 U) :
    {x ∈ U | f x = 0}.Finite :=
  hfU.finite_setOfPred_mem_and_eq_zero_of_isCompact_closure
    (hU_comp.isClosed.closure_eq.symm ▸ hfU.continuousOn) hU_comp.closure hU_conn hf₀ <| by
      simp [hU_comp.isClosed.closure_eq]

/-- Consider a function `f` that is analytic on a neighborhood of a compact preconnected set `U`,
and `f` does not vanish identically on `U`.
Then `f` has finitely many zeros in `U`, `Finset` version. -/
theorem exists_finset_mem_iff_eq_zero (hfU : AnalyticOnNhd 𝕜 f U) (hU_comp : IsCompact U)
    (hU_conn : IsPreconnected U) (hf₀ : ¬EqOn f 0 U) :
    ∃ (s : Finset 𝕜), (∀ x, x ∈ s ↔ x ∈ U ∧ f x = 0) :=
  ⟨hfU.finite_setOfPred_mem_and_eq_zero hU_comp hU_conn hf₀ |>.toFinset, by simp⟩

/-- Consider a function `f` that is analytic on a neighborhood of a preconnected set `U`,
and `f` does not vanish identically on `U`.
Let `s` be a `Finset` such that `x ∈ s` iff `x ∈ U` and `f x = 0`.
In case of a compact set `U`, it exists due to `AnalyticOnNhd.exists_finset_mem_iff_eq_zero`.

Then there exists a function `g` analytic on a neighborhood of `U` such that
- `g z ≠ 0` for all `z ∈ U`;
- `f z = (∏ x ∈ s, (z - x) ^ analyticOrderNatAt f x) • g z` for all `z`.
-/
theorem exists_eq_prod_sub_pow_analyticOrderNatAt_smul_nonzero (hfU : AnalyticOnNhd 𝕜 f U)
    (hU_conn : IsPreconnected U) (hf₀ : ¬EqOn f 0 U)
    {s : Finset 𝕜} (hs : ∀ x, x ∈ s ↔ x ∈ U ∧ f x = 0) :
    ∃ (g : 𝕜 → E),
      AnalyticOnNhd 𝕜 g U ∧
      (∀ z ∈ U, g z ≠ 0) ∧
      (∀ z, f z = (∏ x ∈ s, (z - x) ^ analyticOrderNatAt f x) • g z) := by
  have hsU : ↑s ⊆ U := fun x hx ↦ (hs x).mp hx |>.left
  rcases hfU.exists_eq_prod_sub_pow_analyticOrderNatAt_smul hsU fun x hx ↦
    mt (hfU.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn (hsU hx)) hf₀
    with ⟨g, hgU, hsg, hfg⟩
  refine ⟨g, hgU, fun z hzU hgz ↦ hsg _ ((hs _).mpr ⟨hzU, ?_⟩) hgz, hfg⟩
  rw [hfg, hgz, smul_zero]

end AnalyticOnNhd

namespace AnalyticOn

variable {U : Set 𝕜} {f : 𝕜 → E}

theorem finite_setOfPred_mem_and_eq_zero (hfU : AnalyticOn 𝕜 f U) (hU : IsOpen U)
    (hcont : ContinuousOn f (closure U)) (hU_comp : IsCompact (closure U))
    (hU_conn : IsPreconnected U) (hf₀ : ¬EqOn f 0 U) (hfront : ∀ x ∈ frontier U, f x ≠ 0) :
    {x ∈ U | f x = 0}.Finite := by
  by_contra! hinf
  rcases hinf.exists_accPt_of_subset_isCompact hU_comp (fun x hx ↦ subset_closure hx.1)
    with ⟨z₀, hz₀_mem, hacc⟩
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hacc
  have hfz₀ : f z₀ = 0 := by
    refine hcont z₀ hz₀_mem |>.mono ?_ |>.eq_const_of_mem_closure hacc ?_
    · exact fun x hx ↦ subset_closure hx.1.1
    · exact fun x hx ↦ hx.1.2
  by_cases hz₀_mem' : z₀ ∈ U
  · rw [hU.analyticOn_iff_analyticOnNhd] at hfU
    refine hf₀ <| hfU.eqOn_zero_of_preconnected_of_mem_closure hU_conn hz₀_mem' ?_
    exact closure_mono (by gcongr; apply And.right) hacc
  · exact hfront z₀ ⟨hz₀_mem, fun h ↦ hz₀_mem' <| interior_subset h⟩ hfz₀

end AnalyticOn
