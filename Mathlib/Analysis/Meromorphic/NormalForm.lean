/-
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Meromorphic.Divisor

/-!
# Normal form of meromorphic functions and continuous extension

If a function `f` is meromorphic on `U` and if `g` differs from `f` only along a set that is
codiscrete within `U`, then `g` is likewise meromorphic. The set of meromorphic functions is
therefore huge, and `=ᶠ[codiscreteWithin U]` defines an equivalence relation.

This file implements continuous extension to provide an API that allows picking the 'unique best'
representative of any given equivalence class, where 'best' means that the representative can
locally near any point `x` be written 'in normal form', as `f =ᶠ[𝓝 x] fun z ↦ (z - x) ^ n • g`
where `g` is analytic and does not vanish at `x`.

The relevant notions are `MeromorphicNFAt` and `MeromorphicNFOn`; these guarantee normal
form at a single point and along a set, respectively.
-/

@[expose] public section

open Metric Set WithTop Filter

open scoped Topology Pointwise

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : 𝕜 → E} {g : 𝕜 → 𝕜}
  {x : 𝕜}
  {U : Set 𝕜}

/-!
## Normal form of meromorphic functions at a given point

### Definition and characterizations
-/

variable (f x) in
/--
A function is *meromorphic in normal form* at `x` if it vanishes around `x` or if it can locally
be written as `fun z ↦ (z - x) ^ n • g` where `g` is analytic and does not vanish at `x`.
-/
@[fun_prop]
def MeromorphicNFAt :=
  f =ᶠ[𝓝 x] 0 ∨
    ∃ (n : ℤ) (g : 𝕜 → E), AnalyticAt 𝕜 g x ∧ g x ≠ 0 ∧ f =ᶠ[𝓝 x] (· - x) ^ n • g

/-- This theorem explicitly lists conditions that `MeromorphicNFAt`imposes
compared to `MeromorphicAt`. They are:

- if the meromorphic order is zero, then `f` is continuous (hence, analytic) at the point;
- otherwise, `f x = 0`.
-/
theorem meromorphicNFAt_iff_meromorphicAt_and :
    MeromorphicNFAt f x ↔ MeromorphicAt f x ∧ (meromorphicOrderAt f x = 0 → ContinuousAt f x) ∧
      (meromorphicOrderAt f x ≠ 0 → f x = 0) := by
  simp only [MeromorphicNFAt, meromorphicAt_iff_eventuallyEq_zero_or_exists_order, or_and_right,
    ← exists_and_right, and_assoc]
  refine .or ?_ <| exists₂_congr fun n g ↦ and_congr_right fun hga ↦ and_congr_right fun hg₀ ↦ ?_
  · rw [iff_comm, ← nhdsNE_sup_pure, eventuallyEq_sup, eventuallyEq_pure, and_congr_right_iff]
    intro hf₀
    classical
    simp [meromorphicOrderAt_congr hf₀, continuousAt_iff_punctured_nhds, Pi.zero_def,
      tendsto_congr' hf₀, tendsto_const_nhds.tendsto_iff_eq, meromorphicOrderAt_const]
  · rw [← nhdsNE_sup_pure, eventuallyEq_sup, eventuallyEq_pure, and_congr_right_iff]
    intro hfg
    rcases eq_or_ne n 0 with rfl | hn
    · rw [meromorphicOrderAt_eq_int_of_eventuallyEq hga hg₀ hfg, eq_comm]
      simp_all [continuousAt_iff_punctured_nhds,
        tendsto_congr' hfg,
        hga.continuousAt.continuousWithinAt.tendsto_iff_eq]
    · simp [meromorphicOrderAt_eq_int_of_eventuallyEq hga hg₀ hfg, zero_zpow, hn]

/--
A meromorphic function has normal form at `x` iff it is either analytic there, or if it has a pole
at `x` and takes the default value `0`.
-/
theorem meromorphicNFAt_iff_analyticAt_or :
    MeromorphicNFAt f x ↔
      AnalyticAt 𝕜 f x ∨ (MeromorphicAt f x ∧ meromorphicOrderAt f x < 0 ∧ f x = 0) := by
  rw [meromorphicNFAt_iff_meromorphicAt_and]
  constructor
  · rintro ⟨hfm, hfc, hf₀⟩
    rcases lt_trichotomy (meromorphicOrderAt f x) 0 with h | h | h <;>
      simp [*, ne_iff_lt_or_gt, hfm.analyticAt, lt_asymm, AnalyticAt.of_meromorphicOrderAt_pos]
  · rintro (h | ⟨h₁, h₂, h₃⟩)
    · simp [h.meromorphicAt, h.meromorphicOrderAt_eq_zero_iff, h.continuousAt]
    · simp [*, ne_of_lt]

/-!
### Compare order to zero
-/

/--
If `f` is meromorphic in normal form at `x`, then `f` has order zero iff it does not vanish at `x`.

See `AnalyticAt.order_eq_zero_iff` for an analogous statement about analytic functions.
-/
theorem MeromorphicNFAt.meromorphicOrderAt_eq_zero_iff (hf : MeromorphicNFAt f x) :
    meromorphicOrderAt f x = 0 ↔ f x ≠ 0 := by
  rw [meromorphicNFAt_iff_meromorphicAt_and] at hf
  refine ⟨fun h₁ ↦ ?_, not_imp_comm.2 hf.2.2⟩
  rcases tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hf.1 h₁ with ⟨y, hy₀, hy⟩
  rwa [tendsto_nhds_unique (hf.2.1 h₁).continuousWithinAt hy]

/-- If `f` has nonzero order at `x`, then `f` is in normal form at `x` iff `f x = 0`. -/
theorem meromorphicNFAt_iff_of_meromorphicOrderAt_ne_zero (hf₀ : meromorphicOrderAt f x ≠ 0) :
    MeromorphicNFAt f x ↔ f x = 0 := by
  simp [meromorphicNFAt_iff_meromorphicAt_and, hf₀, meromorphicAt_of_meromorphicOrderAt_ne_zero]

/--
If a function is meromorphic in normal form at `x`, then it has non-negative order iff it is
analytic.
-/
theorem MeromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt (hf : MeromorphicNFAt f x) :
    0 ≤ meromorphicOrderAt f x ↔ AnalyticAt 𝕜 f x := by
  constructor <;> intro h₂f
  · rwa [meromorphicNFAt_iff_analyticAt_or, or_iff_left_of_imp] at hf
    grind only
  · simp [h₂f.meromorphicOrderAt_eq]

alias ⟨MeromorphicNFAt.analyticAt, _⟩ := MeromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt

/--
If a function is meromorphic in normal form at `x` and is not zero at `x`,
then it is analytic at `x`.
-/
theorem MeromorphicNFAt.analyticAt_of_ne_zero (hf : MeromorphicNFAt f x) (h₀ : f x ≠ 0) :
    AnalyticAt 𝕜 f x :=
  hf.analyticAt <| ge_of_eq <| by rwa [hf.meromorphicOrderAt_eq_zero_iff]

/-!
### Relation to other properties of functions
-/

/-- If a function is meromorphic in normal form at `x`, then it is meromorphic at `x`. -/
@[fun_prop] theorem MeromorphicNFAt.meromorphicAt (hf : MeromorphicNFAt f x) :
    MeromorphicAt f x :=
  (meromorphicNFAt_iff_meromorphicAt_and.mp hf).left

open Asymptotics in
lemma MeromorphicNFAt.isTheta_pow_sub
    (hf : MeromorphicNFAt f x) (hf' : meromorphicOrderAt f x ≠ ⊤) :
    f =Θ[𝓝 x] fun z ↦ (z - x) ^ (meromorphicOrderAt f x).untop hf' := by
  rw [← pure_sup_nhdsNE, isTheta_sup, isTheta_pure]
  refine ⟨?_, hf.meromorphicAt.isTheta_pow_sub hf'⟩
  simp [WithTop.untop_eq_iff, hf.meromorphicOrderAt_eq_zero_iff]

/-- Analytic functions are meromorphic in normal form. -/
@[fun_prop] theorem AnalyticAt.meromorphicNFAt (hf : AnalyticAt 𝕜 f x) :
    MeromorphicNFAt f x := by
  simp [meromorphicNFAt_iff_analyticAt_or, hf]

/-- A version of `MeromorphicOn.divisor_nonneg_iff_analyticAt`
that also applies to points outside of `U`. -/
theorem MeromorphicOn.divisor_nonneg_iff_mem_imp_analyticAt (hf : MeromorphicOn f U)
    (hfx : x ∈ U → MeromorphicNFAt f x) :
    0 ≤ divisor f U x ↔ (x ∈ U → AnalyticAt 𝕜 f x) := by
  by_cases hx : x ∈ U
  · simp [hf.divisor_apply, (hfx hx).meromorphicOrderAt_nonneg_iff_analyticAt, hx]
  · simp [hx]

theorem MeromorphicOn.divisor_nonneg_iff_analyticAt (hf : MeromorphicOn f U)
    (hfx : MeromorphicNFAt f x) (hx : x ∈ U) :
    0 ≤ divisor f U x ↔ AnalyticAt 𝕜 f x := by
  simp [hf.divisor_nonneg_iff_mem_imp_analyticAt fun _ ↦ hfx, hx]

/--
Meromorphic functions have normal form outside of a discrete subset in the domain of meromorphicity.
-/
theorem MeromorphicOn.meromorphicNFAt_mem_codiscreteWithin {U : Set 𝕜}
    (hf : MeromorphicOn f U) :
    { x | MeromorphicNFAt f x } ∈ Filter.codiscreteWithin U := by
  filter_upwards [hf.eventually_codiscreteWithin_analyticAt] with _ ha
  exact ha.meromorphicNFAt

/-!
### Local nature of the definition and local identity theorem
-/

/--
*Local identity theorem*: two meromorphic functions in normal form agree in a neighborhood iff
they agree in a pointed neighborhood.

See `ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE` for the analogous statement for
continuous functions.
-/
theorem MeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds {g : 𝕜 → E}
    (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x) :
    f =ᶠ[𝓝[≠] x] g ↔ f =ᶠ[𝓝 x] g := by
  suffices f =ᶠ[𝓝[≠] x] g → f x = g x by simpa [← pure_sup_nhdsNE]
  intro hfg
  rw [meromorphicNFAt_iff_meromorphicAt_and] at hf hg
  by_cases! h : meromorphicOrderAt f x = 0
  · refine tendsto_nhds_unique_of_eventuallyEq (hf.2.1 h).continuousWithinAt
      (hg.2.1 ?_).continuousWithinAt hfg
    rwa [← meromorphicOrderAt_congr hfg]
  · rw [hf.2.2 h, hg.2.2]
    rwa [← meromorphicOrderAt_congr hfg]

/-- Meromorphicity in normal form is a local property. -/
theorem meromorphicNFAt_congr {g : 𝕜 → E} (hfg : f =ᶠ[𝓝 x] g) :
    MeromorphicNFAt f x ↔ MeromorphicNFAt g x := by
  have hfg' : f =ᶠ[𝓝[≠] x] g := hfg.filter_mono nhdsWithin_le_nhds
  simp [meromorphicNFAt_iff_meromorphicAt_and, MeromorphicAt.meromorphicAt_congr hfg',
    meromorphicOrderAt_congr hfg', continuousAt_congr hfg, hfg.eq_of_nhds]

/-!
### Criteria to guarantee normal form
-/

/-- Pointwise scalar multiplication of two meromorphic functions in normal form
is a meromorphic function in normal form,
unless they have opposite nonzero meromorphic order at the point. -/
lemma MeromorphicNFAt.smul {R : Type*} [NormedRing R] [NoZeroDivisors R] [Module R E]
    [IsBoundedSMul R E] [Module.IsTorsionFree R E] [NormedAlgebra 𝕜 R] [IsScalarTower 𝕜 R E]
    {f : 𝕜 → R} {g : 𝕜 → E} (hf : MeromorphicNFAt f x) (hg : MeromorphicNFAt g x)
    (hord : meromorphicOrderAt f x + meromorphicOrderAt g x = 0 → meromorphicOrderAt f x = 0) :
    MeromorphicNFAt (f • g) x := by
  rw [meromorphicNFAt_iff_meromorphicAt_and,
    meromorphicOrderAt_smul hf.meromorphicAt hg.meromorphicAt]
  refine ⟨hf.meromorphicAt.smul hg.meromorphicAt, ?_, ?_⟩
  · intro hfg
    specialize hord hfg
    rw [hord, zero_add] at hfg
    exact hf.analyticAt hord.ge |>.smul (hg.analyticAt hfg.ge) |>.continuousAt
  · intro hfg
    obtain h₀ | h₀ : meromorphicOrderAt f x ≠ 0 ∨ meromorphicOrderAt g x ≠ 0 := by
      simp only [ne_eq, ← not_and_or]
      rintro ⟨hf₀, hg₀⟩
      simp_all
    all_goals simp_all [meromorphicOrderAt_eq_zero_iff]

/--
If `f` is meromorphic in normal form at `x` and `g` is analytic without zero at `x`, then `g • f` is
meromorphic in normal form at `x`.

For a more precise condition see `MeromorphicNFAt.smul`.
-/
lemma AnalyticAt.smul_meromorphicNFAt {R : Type*} [NormedRing R] [NoZeroDivisors R] [Module R E]
    [IsBoundedSMul R E] [Module.IsTorsionFree R E] [NormedAlgebra 𝕜 R] [IsScalarTower 𝕜 R E]
    {f : 𝕜 → R} {g : 𝕜 → E} (hf : AnalyticAt 𝕜 f x) (hg : MeromorphicNFAt g x) (hf₀ : f x ≠ 0) :
    MeromorphicNFAt (f • g) x :=
  hf.meromorphicNFAt.smul hg fun _ ↦ hf.meromorphicOrderAt_eq_zero_iff.mpr hf₀


@[deprecated (since := "2026-12-26")]
alias MeromorphicNFAt.smul_analytic := AnalyticAt.smul_meromorphicNFAt

@[fun_prop]
theorem MeromorphicNFAt.const_smul {R : Type*} [NormedRing R] [NoZeroDivisors R] [Module R E]
    [IsBoundedSMul R E] [Module.IsTorsionFree R E] [NormedAlgebra 𝕜 R] [IsScalarTower 𝕜 R E]
    (hf : MeromorphicNFAt f x) (c : R) : MeromorphicNFAt (c • f) x :=
  analyticAt_const.meromorphicNFAt.smul hf <| by
    classical by_cases hc : c = 0 <;> simp [hc, meromorphicOrderAt_const]

@[deprecated (since := "2026-12-26")]
alias MeromorphicNFAt.smul_const := AnalyticAt.const_smul

/--
If `f` is any function and `g` is analytic without zero at `z₀`, then `f` is meromorphic in normal
form at `z₀` iff `g • f` is meromorphic in normal form at `z₀`.
-/
theorem meromorphicNFAt_smul_iff_right_of_analyticAt (h₁g : AnalyticAt 𝕜 g x) (h₂g : g x ≠ 0) :
    MeromorphicNFAt (g • f) x ↔ MeromorphicNFAt f x where
  mp hprod := by
    have : f =ᶠ[𝓝 x] g⁻¹ • g • f := by
      filter_upwards [h₁g.continuousAt.preimage_mem_nhds (compl_singleton_mem_nhds_iff.mpr h₂g)]
      intro y hy
      rw [Set.preimage_compl, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_singleton_iff] at hy
      simp [hy]
    rw [meromorphicNFAt_congr this]
    exact (h₁g.inv h₂g).smul_meromorphicNFAt  hprod (inv_ne_zero h₂g)
  mpr hf := h₁g.smul_meromorphicNFAt hf h₂g

/--
If `f` is any function and `g` is analytic without zero at `z₀`, then `f` is meromorphic in normal
form at `z₀` iff `g * f` is meromorphic in normal form at `z₀`.
-/
theorem meromorphicNFAt_mul_iff_right {f : 𝕜 → 𝕜} (h₁g : AnalyticAt 𝕜 g x)
    (h₂g : g x ≠ 0) :
    MeromorphicNFAt (g * f) x ↔ MeromorphicNFAt f x :=
  meromorphicNFAt_smul_iff_right_of_analyticAt h₁g h₂g

/--
If `f` is any function and `g` is analytic without zero at `z₀`, then `f` is meromorphic in normal
form at `z₀` iff `f * g` is meromorphic in normal form at `z₀`.
-/
theorem meromorphicNFAt_mul_iff_left {f : 𝕜 → 𝕜} (h₁g : AnalyticAt 𝕜 g x)
    (h₂g : g x ≠ 0) :
    MeromorphicNFAt (f * g) x ↔ MeromorphicNFAt f x := by
  rw [mul_comm, ← smul_eq_mul]
  exact meromorphicNFAt_smul_iff_right_of_analyticAt h₁g h₂g

/--
A product of meromorphic functions in normal form is in normal form if at most one of the factors
vanishes.
-/
@[to_fun meromorphicNFAt_fun_prod]
theorem meromorphicNFAt_prod {x : 𝕜} {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜}
    (h₁f : ∀ i ∈ s, MeromorphicNFAt (f i) x)
    (h₂f : Set.Subsingleton {σ ∈ s | f σ x = 0}) :
    MeromorphicNFAt (∏ i ∈ s, f i) x := by
  classical
  have h₃f {τ : ι} (h₁τ : τ ∈ s) (h₂τ : τ ∉ {σ ∈ s | f σ x = 0}) :
      AnalyticAt 𝕜 (f τ) x := by
    rw [← (h₁f τ h₁τ).meromorphicOrderAt_nonneg_iff_analyticAt]
    apply ((h₁f τ h₁τ).meromorphicOrderAt_eq_zero_iff.2 _).symm.le
    grind
  by_cases h₄f : {σ ∈ s | f σ x = 0} = ∅
  · exact (Finset.analyticAt_prod _ (fun σ hσ ↦ h₃f hσ (by aesop))).meromorphicNFAt
  rw [Finset.filter_eq_empty_iff] at h₄f
  push Not at h₄f
  obtain ⟨τ, h₁τ, h₂τ⟩ := h₄f
  have {μ : ι} (hμ : μ ∈ s.erase τ) : f μ x ≠ 0 := by
    by_contra
    have : τ = μ := h₂f (by aesop) (by aesop)
    aesop
  rw [← Finset.mul_prod_erase _ _ h₁τ, meromorphicNFAt_mul_iff_left]
  · apply h₁f τ h₁τ
  · apply Finset.analyticAt_prod _ (fun μ hμ ↦ h₃f (Finset.mem_of_mem_erase hμ) (by aesop))
  · rw [Finset.prod_apply, Finset.prod_ne_zero_iff]
    aesop

/--
A finprod of meromorphic functions in normal form is in normal form if at most one of the factors
vanishes.
-/
theorem meromorphicNFAt_finprod {x : 𝕜} {ι : Type*} {f : ι → 𝕜 → 𝕜}
    (h₁f : ∀ i, MeromorphicNFAt (f i) x) (h₂f : Set.Subsingleton {σ | f σ x = 0}) :
    MeromorphicNFAt (∏ᶠ i, f i) x := by
  by_cases h₃f : Function.HasFiniteMulSupport f
  · simp_rw [finprod_eq_prod f h₃f]
    exact meromorphicNFAt_prod (by aesop) (fun _ _ _ _ ↦ by aesop)
  · exact finprod_of_not_hasFiniteMulSupport h₃f ▸ analyticAt_const.meromorphicNFAt

/-- MeromorphicNFAt is invariant under scaling. -/
@[to_fun (attr := simp) meromorphicNFAt_fun_const_smul_iff_meromorphicNFAt]
theorem meromorphicNFAt_const_smul_iff_meromorphicNFAt {s : 𝕜} (hs : s ≠ 0) :
    MeromorphicNFAt (s • f) x ↔ MeromorphicNFAt f x := by
  constructor
  <;> intro hf
  · rw [((eq_inv_smul_iff₀ hs).mpr rfl : f = s⁻¹ • s • f)]
    fun_prop
  · fun_prop

/-- Integer powers of meromorphic functions in normal form are in normal form. -/
@[to_fun (attr := fun_prop)]
theorem MeromorphicNFAt.zpow {f : 𝕜 → 𝕜} {n : ℤ} {x : 𝕜} (hf : MeromorphicNFAt f x) :
    MeromorphicNFAt (f ^ n) x := by
  rw [meromorphicNFAt_iff_meromorphicAt_and, meromorphicOrderAt_zpow hf.meromorphicAt]
  use hf.meromorphicAt.zpow _
  simp +contextual [hf.meromorphicOrderAt_eq_zero_iff, or_imp, continuousAt_const,
    Pi.pow_def, (hf.analyticAt_of_ne_zero _).continuousAt.zpow₀]

/-- If `f` is meromorphic in normal form, then so is its inverse. -/
@[to_fun (attr := fun_prop)]
theorem MeromorphicNFAt.inv {f : 𝕜 → 𝕜} (hf : MeromorphicNFAt f x) :
    MeromorphicNFAt f⁻¹ x := by
  simp only [meromorphicNFAt_iff_meromorphicAt_and, meromorphicOrderAt_inv, neg_eq_zero,
    Pi.inv_apply, inv_eq_zero, MeromorphicAt.inv_iff, ne_eq]
  gconvert meromorphicNFAt_iff_meromorphicAt_and.mp hf
  exact this.inv₀ <| hf.meromorphicOrderAt_eq_zero_iff.mp ‹_›

/-- A function to 𝕜 is meromorphic in normal form at a point iff its inverse is. -/
@[simp] theorem meromorphicNFAt_inv {f : 𝕜 → 𝕜} : MeromorphicNFAt f⁻¹ x ↔ MeromorphicNFAt f x :=
  ⟨fun h ↦ by simpa using h.inv, .inv⟩

@[to_fun (attr := fun_prop)]
theorem AnalyticAt.div_meromorphicNFAt {f : 𝕜 → 𝕜} {g : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x)
    (hg : MeromorphicNFAt g x) (hor : f x ≠ 0 ∨ g x ≠ 0) : MeromorphicNFAt (f / g) x := by
  rw [div_eq_mul_inv]
  rcases hor with hfne | hgne
  · grind [meromorphicNFAt_mul_iff_right, hg.inv]
  · have hf := hf.meromorphicNFAt
    have hgAnalytic : AnalyticAt 𝕜 g x := by grind [meromorphicNFAt_iff_analyticAt_or]
    have hgInvAnalytic : AnalyticAt 𝕜 g⁻¹ x := hgAnalytic.inv hgne
    rwa [← meromorphicNFAt_mul_iff_left hgInvAnalytic (inv_ne_zero hgne)] at hf

@[deprecated (since := "2026-12-26")]
alias MeromorphicNFOn.div := AnalyticAt.div_meromorphicNFAt

/--
The composition of a meromorphic function in normal form and an analytic function is meromorphic in
normal form.
-/
@[fun_prop]
theorem MeromorphicNFAt.comp_analyticAt (hf : MeromorphicNFAt f (g x)) (hg : AnalyticAt 𝕜 g x) :
    MeromorphicNFAt (f ∘ g) x := by
  by_cases hgc : EventuallyConst g (𝓝 x)
  · rw [meromorphicNFAt_congr (hgc.comp f |>.eventuallyEq (pure_le_nhds _))]
    exact analyticAt_const.meromorphicNFAt
  · simp only [meromorphicNFAt_iff_meromorphicAt_and,
      hf.meromorphicAt.meromorphicOrderAt_comp hg hgc]
    simp +contextual [hf.meromorphicOrderAt_eq_zero_iff, analyticOrderAt_eq_zero,
      hg.fun_sub analyticAt_const, hf.meromorphicAt.comp_analyticAt hg,
      (hf.analyticAt_of_ne_zero _).continuousAt.comp hg.continuousAt]

/--
A function is meromorphic in normal form at a point iff it is meromorphic in normal form after
composition with an analytic function of nonvanishing derivative, such as translation.
-/
theorem meromorphicNFAt_comp_iff_of_deriv_ne_zero [CompleteSpace 𝕜] [CharZero 𝕜] {x : 𝕜}
    {g : 𝕜 → 𝕜} (hg : AnalyticAt 𝕜 g x) (hg' : deriv g x ≠ 0) :
    MeromorphicNFAt (f ∘ g) x ↔ MeromorphicNFAt f (g x) := by
  simp [meromorphicNFAt_iff_analyticAt_or, analyticAt_comp_iff_of_deriv_ne_zero hg hg',
    meromorphicAt_comp_iff_of_deriv_ne_zero hg hg',
    meromorphicOrderAt_comp_of_deriv_ne_zero hg hg']

/-- `MeromorphicNFAt` is invariant under translation. -/
@[to_fun meromorphicNFAt_fun_comp_add_const_iff_meromorphicNFAt]
theorem meromorphicNFAt_comp_add_const_iff_meromorphicNFAt {c : 𝕜} {f : 𝕜 → E} :
    MeromorphicNFAt (f ∘ (· + c)) x ↔ MeromorphicNFAt f (x + c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show f = ((f ∘ fun x ↦ x + c) ∘ fun z ↦ z - c) by aesop]
    rw [show x = (x + c) - c by ring] at h
    exact h.comp_analyticAt (g := fun z ↦ z - c) (by fun_prop)
  · exact h.comp_analyticAt (g := fun z ↦ z + c) (by fun_prop)

/-- `MeromorphicNFAt` is invariant under translation. -/
@[to_fun meromorphicNFAt_fun_comp_sub_const_iff_meromorphicNFAt]
theorem meromorphicNFAt_comp_sub_const_iff_meromorphicNFAt {c : 𝕜} {f : 𝕜 → E} :
    MeromorphicNFAt (f ∘ (· - c)) x ↔ MeromorphicNFAt f (x - c) := by
  simp_rw [sub_eq_add_neg, meromorphicNFAt_comp_add_const_iff_meromorphicNFAt]

/-!
### Continuous extension and conversion to normal form
-/

theorem exists_meromorphicNFAt_update [DecidableEq 𝕜] (h : MeromorphicAt f x) :
    ∃ c, MeromorphicNFAt (Function.update f x c) x := by
  have heq {c} : Function.update f x c =ᶠ[𝓝[≠] x] f :=
    Function.update_eventuallyEq_nhdsNE _ _ _ _
  by_cases! ho : meromorphicOrderAt f x = 0
  · have := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero h ho |>.imp fun _ ↦ And.right
    simp [meromorphicNFAt_iff_meromorphicAt_and, MeromorphicAt.meromorphicAt_congr heq,
      meromorphicOrderAt_congr heq, ho, h, this]
  · simp [meromorphicNFAt_iff_meromorphicAt_and, MeromorphicAt.meromorphicAt_congr heq,
      meromorphicOrderAt_congr heq, ho, h]

variable (f x) in
/-- If `f` is meromorphic at `x`, convert `f` to normal form at `x` by changing its value at `x`.
Otherwise, returns the 0 function. -/
@[no_expose]
noncomputable def toMeromorphicNFAt :
    𝕜 → E := by
  classical exact
    if hf : MeromorphicAt f x then
      Function.update f x (exists_meromorphicNFAt_update hf).choose
    else
      0

/-- After conversion to normal form at `x`, the function has normal form. -/
theorem meromorphicNFAt_toMeromorphicNFAt :
    MeromorphicNFAt (toMeromorphicNFAt f x) x := by
  classical
  by_cases hf : MeromorphicAt f x
  · simp only [toMeromorphicNFAt, dite_eq_left hf]
    exact exists_meromorphicNFAt_update hf |>.choose_spec
  · simp [toMeromorphicNFAt, hf, analyticAt_const.meromorphicNFAt, Pi.zero_def]

/-- Conversion to normal form at `x` changes the value only at x. -/
lemma MeromorphicAt.eqOn_compl_singleton_toMeromorphicNFAt (hf : MeromorphicAt f x) :
    Set.EqOn f (toMeromorphicNFAt f x) {x}ᶜ :=
  fun _ _ ↦ by simp_all [toMeromorphicNFAt]

/-- If `f` is not meromorphic, conversion to normal form at `x` maps the function to `0`. -/
@[simp] lemma toMeromorphicNFAt_of_not_meromorphicAt (hf : ¬MeromorphicAt f x) :
    toMeromorphicNFAt f x = 0 := by
  simp [toMeromorphicNFAt, hf]

/-- Conversion to normal form at `x` changes the value only at x. -/
lemma MeromorphicAt.eq_nhdsNE_toMeromorphicNFAt (hf : MeromorphicAt f x) :
    f =ᶠ[𝓝[≠] x] toMeromorphicNFAt f x :=
  eventually_nhdsWithin_of_forall (fun _ hz ↦ hf.eqOn_compl_singleton_toMeromorphicNFAt hz)

@[simp]
lemma MeromorphicAt.meromorphicOrderAt_toMeromorphicNFAt (hf : MeromorphicAt f x) :
    meromorphicOrderAt (toMeromorphicNFAt f x) x = meromorphicOrderAt f x :=
  (meromorphicOrderAt_congr hf.eq_nhdsNE_toMeromorphicNFAt).symm

lemma MeromorphicAt.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero
    (hf : MeromorphicAt f x) :
    meromorphicOrderAt f x = 0 ↔ toMeromorphicNFAt f x x ≠ 0 := by
  simp [← meromorphicNFAt_toMeromorphicNFAt.meromorphicOrderAt_eq_zero_iff, hf]

@[simp] lemma toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero
    (horder : meromorphicOrderAt f x ≠ 0) : toMeromorphicNFAt f x x = 0 :=
  meromorphicAt_of_meromorphicOrderAt_ne_zero horder
    |>.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.not_left.mp horder

lemma MeromorphicAt.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt
    (hf : MeromorphicAt f x) :
    0 ≤ meromorphicOrderAt f x ↔ AnalyticAt 𝕜 (toMeromorphicNFAt f x) x := by
  simp [← meromorphicNFAt_toMeromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt, hf]

@[gcongr]
lemma toMeromorphicNFAt_eventuallyEq_nhds_congr {f g : 𝕜 → E} (hfg : f =ᶠ[𝓝[≠] x] g) :
    toMeromorphicNFAt f x =ᶠ[𝓝 x] toMeromorphicNFAt g x := by
  by_cases hf : MeromorphicAt f x
  · exact meromorphicNFAt_toMeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        meromorphicNFAt_toMeromorphicNFAt |>.mp <| hf.eq_nhdsNE_toMeromorphicNFAt.symm.trans
      <| hfg.trans ((MeromorphicAt.meromorphicAt_congr hfg).mp hf).eq_nhdsNE_toMeromorphicNFAt
  · simp [hf, MeromorphicAt.meromorphicAt_congr hfg |>.not.mp]

@[simp]
lemma MeromorphicAt.toMeromorphicNFAt_eventuallyEq_nhds_iff {f g : 𝕜 → E} (hf : MeromorphicAt f x)
    (hg : MeromorphicAt g x) :
    toMeromorphicNFAt f x =ᶠ[𝓝 x] toMeromorphicNFAt g x ↔ f =ᶠ[𝓝[≠] x] g where
  mp h :=
    hf.eq_nhdsNE_toMeromorphicNFAt.trans (h.filter_mono nhdsWithin_le_nhds)
      |>.trans hg.eq_nhdsNE_toMeromorphicNFAt.symm
  mpr := toMeromorphicNFAt_eventuallyEq_nhds_congr

private lemma toMeromorphicNFAt_eq_self_aux (hf : MeromorphicAt f x)
    (hx : toMeromorphicNFAt f x x = f x) : toMeromorphicNFAt f x = f := by
  simp_all [toMeromorphicNFAt]

theorem toMeromorphicNFAt_apply_eq_self (hf : MeromorphicAt f x) :
    toMeromorphicNFAt f x x = f x ↔ MeromorphicNFAt f x where
  mp h := toMeromorphicNFAt_eq_self_aux hf h ▸ meromorphicNFAt_toMeromorphicNFAt
  mpr h := EventuallyEq.eq_of_nhds <| by
    rw [← meromorphicNFAt_toMeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds h]
    exact hf.eq_nhdsNE_toMeromorphicNFAt.symm

/-- If `f` has normal form at `x`, then `f` equals `f.toNF`. -/
@[simp] theorem toMeromorphicNFAt_eq_self :
    toMeromorphicNFAt f x = f ↔ MeromorphicNFAt f x where
  mp h := h ▸ meromorphicNFAt_toMeromorphicNFAt
  mpr h := toMeromorphicNFAt_eq_self_aux h.meromorphicAt <|
    (toMeromorphicNFAt_apply_eq_self h.meromorphicAt).2 h

/-!
## Normal form of meromorphic functions on a given set

### Definition
-/

/-- A function is 'meromorphic in normal form' on `U` if has normal form at every point of `U`. -/
def MeromorphicNFOn (f : 𝕜 → E) (U : Set 𝕜) := ∀ ⦃z⦄, z ∈ U → MeromorphicNFAt f z

/-!
### Relation to other properties of functions
-/

/-- If a function is meromorphic in normal form on `U`, then it is meromorphic on `U`. -/
theorem MeromorphicNFOn.meromorphicOn (hf : MeromorphicNFOn f U) :
    MeromorphicOn f U := fun _ hz ↦ (hf hz).meromorphicAt

/--
If a function is meromorphic in normal form on `U`, then its divisor is non-negative iff it is
analytic.
-/
theorem MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd
    (h₁f : MeromorphicNFOn f U) :
    0 ≤ MeromorphicOn.divisor f U ↔ AnalyticOnNhd 𝕜 f U := by
  simp [Function.locallyFinsuppWithin.le_def, Pi.le_def,
    h₁f.meromorphicOn.divisor_nonneg_iff_mem_imp_analyticAt (@h₁f _), AnalyticOnNhd]

/-- Analytic functions are meromorphic in normal form. -/
theorem AnalyticOnNhd.meromorphicNFOn (h₁f : AnalyticOnNhd 𝕜 f U) :
    MeromorphicNFOn f U := fun z hz ↦ (h₁f z hz).meromorphicNFAt

/-!
### Divisors and zeros of meromorphic functions in normal form.
-/

/--
If `f` is meromorphic in normal form on `U` and nowhere locally constant zero, then its zero set
equals the support of the associated divisor.
-/
theorem MeromorphicNFOn.zero_set_eq_divisor_support (h₁f : MeromorphicNFOn f U)
    (h₂f : ∀ u : U, meromorphicOrderAt f u ≠ ⊤) :
    U ∩ f ⁻¹' {0} = Function.support (MeromorphicOn.divisor f U) := by
  ext u
  constructor <;> intro hu
  · simp_all only [ne_eq, Subtype.forall, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Function.mem_support, h₁f.meromorphicOn, MeromorphicOn.divisor_apply,
      WithTop.untop₀_eq_zero, (h₁f hu.1).meromorphicOrderAt_eq_zero_iff, not_true_eq_false, or_self,
      not_false_eq_true]
  · simp only [Function.mem_support, ne_eq] at hu
    constructor
    · exact (MeromorphicOn.divisor f U).supportWithinDomain hu
    · rw [Set.mem_preimage, Set.mem_singleton_iff]
      have := h₁f ((MeromorphicOn.divisor f U).supportWithinDomain hu)
        |>.meromorphicOrderAt_eq_zero_iff.not
      simp only [h₁f.meromorphicOn, (MeromorphicOn.divisor f U).supportWithinDomain hu,
        MeromorphicOn.divisor_apply, WithTop.untop₀_eq_zero, not_or] at hu
      simp_all [hu.1]

/-!
### Criteria to guarantee normal form
-/

/--
If `f` is any function and `g` is analytic without zero on `U`, then `f` is meromorphic in normal
form on `U` iff `g • f` is meromorphic in normal form on `U`.
-/
theorem meromorphicNFOn_smul_iff_right_of_analyticOnNhd {g : 𝕜 → 𝕜} (h₁g : AnalyticOnNhd 𝕜 g U)
    (h₂g : ∀ u ∈ U, g u ≠ 0) :
    MeromorphicNFOn (g • f) U ↔ MeromorphicNFOn f U := by
  constructor <;> intro h z hz
  · rw [← meromorphicNFAt_smul_iff_right_of_analyticAt (h₁g z hz) (h₂g z hz)]
    exact h hz
  · apply (h₁g z hz).smul_meromorphicNFAt (h hz)
    exact h₂g z hz

/--
If `f` is any function and `g` is analytic without zero in `U`, then `f` is meromorphic in normal
form on `U` iff `g * f` is meromorphic in normal form on `U`.
-/
theorem meromorphicNFOn_mul_iff_right_of_analyticOnNhd {f g : 𝕜 → 𝕜} (h₁g : AnalyticOnNhd 𝕜 g U)
    (h₂g : ∀ u ∈ U, g u ≠ 0) :
    MeromorphicNFOn (g * f) U ↔ MeromorphicNFOn f U := by
  rw [← smul_eq_mul]
  exact meromorphicNFOn_smul_iff_right_of_analyticOnNhd h₁g h₂g

/--
If `f` is any function and `g` is analytic without zero in `U`, then `f` is meromorphic in normal
form on `U` iff `f * g` is meromorphic in normal form on `U`.
-/
theorem meromorphicNFOn_mul_iff_left_of_analyticOnNhd {f g : 𝕜 → 𝕜} (h₁g : AnalyticOnNhd 𝕜 g U)
    (h₂g : ∀ u ∈ U, g u ≠ 0) :
    MeromorphicNFOn (f * g) U ↔ MeromorphicNFOn f U := by
  rw [mul_comm, ← smul_eq_mul]
  exact meromorphicNFOn_mul_iff_right_of_analyticOnNhd h₁g h₂g

/--
A product of meromorphic functions in normal form is in normal form if at most one of the factors
vanishes.
-/
@[to_fun meromorphicNFOn_fun_prod]
theorem meromorphicNFOn_prod {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜}
    (h₁f : ∀ i ∈ s, MeromorphicNFOn (f i) U)
    (h₂f : ∀ x ∈ U, Set.Subsingleton {σ ∈ s | f σ x = 0}) :
    MeromorphicNFOn (∏ i ∈ s, f i) U :=
  fun x hx ↦ meromorphicNFAt_prod (h₁f · · hx) (h₂f x hx)

/--
A finprod of meromorphic functions in normal form is in normal form if at most one of the factors
vanishes.
-/
theorem meromorphicNFOn_finprod {ι : Type*} {f : ι → 𝕜 → 𝕜} (h₁f : ∀ i, MeromorphicNFOn (f i) U)
    (h₂f : ∀ x ∈ U, Set.Subsingleton {σ | f σ x = 0}) :
  MeromorphicNFOn (∏ᶠ i, f i) U :=
  fun x hx ↦ meromorphicNFAt_finprod (h₁f · hx) (h₂f x hx)

/-- MeromorphicNFOn is invariant under scaling. -/
@[to_fun (attr := simp) meromorphicNFOn_fun_const_smul_iff_meromorphicNFOn]
theorem meromorphicNFOn_const_smul_iff_meromorphicNFOn {s : 𝕜} (hs : s ≠ 0) :
    MeromorphicNFOn (s • f) U ↔ MeromorphicNFOn f U :=
  ⟨fun hf _ hx ↦ (meromorphicNFAt_const_smul_iff_meromorphicNFAt hs).mp (hf hx),
    fun hf _ hx ↦ (meromorphicNFAt_const_smul_iff_meromorphicNFAt hs).mpr (hf hx)⟩

/-- Integer powers of meromorphic functions in normal form are in normal form. -/
@[to_fun]
theorem MeromorphicNFOn.zpow {f : 𝕜 → 𝕜} {n : ℤ} {U : Set 𝕜} (hf : MeromorphicNFOn f U) :
    MeromorphicNFOn (f ^ n) U := fun _ hz ↦ (hf hz).zpow


/-- A function to 𝕜 is meromorphic in normal form on `U` iff its inverse is. -/
@[to_fun meromorphicNFOn_fun_inv]
theorem meromorphicNFOn_inv {f : 𝕜 → 𝕜} : MeromorphicNFOn f⁻¹ U ↔ MeromorphicNFOn f U := by
  simp [MeromorphicNFOn]

@[to_fun]
protected alias ⟨_, MeromorphicNFOn.inv⟩ := meromorphicNFOn_inv

/-- `MeromorphicNFOn` is invariant under translation. -/
@[to_fun meromorphicNFOn_fun_comp_add_const_iff_meromorphicNFOn]
theorem meromorphicNFOn_comp_add_const_iff_meromorphicNFOn {c : 𝕜} {U : Set 𝕜} :
    MeromorphicNFOn (f ∘ (· + c)) U ↔ MeromorphicNFOn f (U + {c}) := by
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [add_singleton, mem_image] at hy
    obtain ⟨x, h₁x, h₂x⟩ := hy
    simpa [← h₂x, ← meromorphicNFAt_comp_add_const_iff_meromorphicNFAt] using h h₁x
  · rw [meromorphicNFAt_comp_add_const_iff_meromorphicNFAt]
    aesop

/-- `MeromorphicNFOn` is invariant under translation. -/
@[to_fun meromorphicNFOn_fun_comp_sub_const_iff_meromorphicNFOn]
theorem meromorphicNFOn_comp_sub_const_iff_meromorphicNFOn {c : 𝕜} {U : Set 𝕜} :
    MeromorphicNFOn (f ∘ (· - c)) U ↔ MeromorphicNFOn f (U - {c}) := by
  simp_rw [sub_eq_add_neg, meromorphicNFOn_comp_add_const_iff_meromorphicNFOn, neg_singleton]

/-- `MeromorphicNFOn` is invariant under translation, special case where the set is a ball. -/
@[to_fun (attr := simp) meromorphicNFOn_ball_fun_comp_sub_const_iff_meromorphicNFOn_ball]
theorem meromorphicNFOn_ball_comp_sub_const_iff_meromorphicNFOn_ball {c : 𝕜} {R : ℝ} :
    MeromorphicNFOn (f ∘ (· - c)) (ball c R) ↔ MeromorphicNFOn f (ball 0 R) := by
  rw [meromorphicNFOn_comp_sub_const_iff_meromorphicNFOn, ball_sub_singleton, sub_self]

/--
`MeromorphicNFOn` is invariant under translation, special case where the set is a closed ball.
-/
@[to_fun (attr := simp)
  meromorphicNFOn_closedBall_fun_comp_sub_const_iff_meromorphicNFOn_closedBall]
theorem meromorphicNFOn_closedBall_comp_sub_const_iff_meromorphicNFOn_closedBall {c : 𝕜} {R : ℝ} :
    MeromorphicNFOn (f ∘ (· - c)) (closedBall c R) ↔ MeromorphicNFOn f (closedBall 0 R) := by
  rw [meromorphicNFOn_comp_sub_const_iff_meromorphicNFOn, closedBall_sub_singleton, sub_self]

/-- `MeromorphicNFOn` is invariant under translation, special case where the set is a sphere. -/
@[to_fun (attr := simp) meromorphicNFOn_sphere_fun_comp_sub_const_iff_meromorphicNFOn_sphere]
theorem meromorphicNFOn_sphere_comp_sub_const_iff_meromorphicNFOn_sphere {c : 𝕜} {R : ℝ} :
    MeromorphicNFOn (f ∘ (· - c)) (sphere c R) ↔ MeromorphicNFOn f (sphere 0 R) := by
  rw [meromorphicNFOn_comp_sub_const_iff_meromorphicNFOn, sphere_sub_singleton, sub_self]

/-!
### Continuous extension and conversion to normal form
-/

variable (f U) in
/--
If `f` is meromorphic on `U`, convert `f` to normal form on `U` by changing its values along a
discrete subset within `U`. Otherwise, returns the 0 function.
-/
@[no_expose]
noncomputable def toMeromorphicNFOn :
    𝕜 → E := by
  by_cases h₁f : MeromorphicOn f U
  · intro z
    by_cases hz : z ∈ U
    · exact toMeromorphicNFAt f z z
    · exact f z
  · exact 0

/-- If `f` is not meromorphic on `U`, conversion to normal form maps the function to `0`. -/
@[simp] lemma toMeromorphicNFOn_of_not_meromorphicOn (hf : ¬MeromorphicOn f U) :
    toMeromorphicNFOn f U = 0 := by
  simp [toMeromorphicNFOn, hf]

/--
If `f` is meromorphic on `U` and `x ∈ U`, then `f` and its conversion to normal form on `U` agree in
a punctured neighborhood of `x`.
-/
theorem MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (hf : MeromorphicOn f U) (hx : x ∈ U) :
    toMeromorphicNFOn f U =ᶠ[𝓝[≠] x] f := by
  filter_upwards [hf.eventually_analyticAt_or_mem_compl hx] with a ha
  rcases ha with ha | ha
  · simp [toMeromorphicNFOn, hf, ← (toMeromorphicNFAt_eq_self.2 ha.meromorphicNFAt).symm]
  · simp only [Set.mem_compl_iff] at ha
    simp [toMeromorphicNFOn, ha, hf]

/--
If `f` is meromorphic on `U` and `x ∈ U`, then conversion to normal form at `x` and conversion to
normal form on `U` agree in a neighborhood of `x`.
-/
theorem toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (hf : MeromorphicOn f U)
    (hx : x ∈ U) :
    toMeromorphicNFOn f U =ᶠ[𝓝 x] toMeromorphicNFAt f x := by
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
  · exact (hf.toMeromorphicNFOn_eq_self_on_nhdsNE hx).trans (hf x hx).eq_nhdsNE_toMeromorphicNFAt
  · simp [toMeromorphicNFOn, hf, hx]

/--
If `f` is meromorphic on `U` and `x ∈ U`, then conversion to normal form at `x` and conversion to
normal form on `U` agree at `x`.
-/
theorem toMeromorphicNFOn_eq_toMeromorphicNFAt (hf : MeromorphicOn f U)
    (hx : x ∈ U) :
    toMeromorphicNFOn f U x = toMeromorphicNFAt f x x := by
  apply Filter.EventuallyEq.eq_of_nhds (g := toMeromorphicNFAt f x)
  simp [(toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hf hx).trans]

variable (f U) in
/-- After conversion to normal form on `U`, the function has normal form. -/
theorem meromorphicNFOn_toMeromorphicNFOn :
    MeromorphicNFOn (toMeromorphicNFOn f U) U := by
  by_cases hf : MeromorphicOn f U
  · intro z hz
    rw [meromorphicNFAt_congr (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hf hz)]
    exact meromorphicNFAt_toMeromorphicNFAt
  · simpa [hf] using! analyticOnNhd_const.meromorphicNFOn

/-- Conversion of normal form does not affect orders. -/
@[simp] theorem meromorphicOrderAt_toMeromorphicNFOn (hf : MeromorphicOn f U) (hx : x ∈ U) :
    meromorphicOrderAt (toMeromorphicNFOn f U) x = meromorphicOrderAt f x := by
  apply meromorphicOrderAt_congr
  exact hf.toMeromorphicNFOn_eq_self_on_nhdsNE hx

/-- Conversion of normal form does not affect divisors. -/
@[simp] theorem MeromorphicOn.divisor_toMeromorphicNFOn :
    divisor (toMeromorphicNFOn f U) U = divisor f U := by
  by_cases hf : MeromorphicOn f U
  · ext z
    by_cases hz : z ∈ U <;> simp [hf, (meromorphicNFOn_toMeromorphicNFOn f U).meromorphicOn, hz]
  · simp [hf, Pi.zero_def]

@[deprecated (since := "2026-12-26")]
alias MeromorphicOn.divisor_of_toMeromorphicNFOn := MeromorphicOn.divisor_toMeromorphicNFOn

/-- Conversion to normal form on `U` does not change values outside of `U`. -/
@[simp] lemma toMeromorphicNFOn_eq_self_on_compl (hf : MeromorphicOn f U) :
    Set.EqOn (toMeromorphicNFOn f U) f Uᶜ := by
  intro x hx
  simp_all [toMeromorphicNFOn]

theorem toMeromorphicNFOn_apply_eq_self (hf : MeromorphicOn f U) :
    toMeromorphicNFOn f U x = f x ↔ (x ∈ U → MeromorphicNFAt f x) := by
  by_cases hxU : x ∈ U
  · simp [toMeromorphicNFOn, hf, hf x hxU, hxU, toMeromorphicNFAt_apply_eq_self]
  · simp [toMeromorphicNFOn, hxU, hf]

/-- If `f` has normal form on `U`, then `f` equals `toMeromorphicNFOn f U`. -/
@[simp] theorem toMeromorphicNFOn_eq_self :
    toMeromorphicNFOn f U = f ↔ MeromorphicNFOn f U := by
  constructor <;> intro h
  · rw [h.symm]
    apply meromorphicNFOn_toMeromorphicNFOn
  · ext x
    simpa only [toMeromorphicNFOn_apply_eq_self h.meromorphicOn] using @h x

/-- Conversion to normal form on `U` changes the value only along a discrete subset of `U`. -/
theorem toMeromorphicNFOn_eventuallyEq_codiscreteWithin (hf : MeromorphicOn f U) :
    toMeromorphicNFOn f U =ᶠ[Filter.codiscreteWithin U] f := by
  filter_upwards [hf.eventually_codiscreteWithin_analyticAt] with a h₁a
  simp [toMeromorphicNFOn_apply_eq_self hf, h₁a.meromorphicNFAt]

@[deprecated (since := "2026-12-26")]
alias toMeromorphicNFOn_eqOn_codiscrete := toMeromorphicNFOn_eventuallyEq_codiscreteWithin
