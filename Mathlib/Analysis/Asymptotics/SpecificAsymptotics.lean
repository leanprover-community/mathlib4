/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# A collection of specific asymptotic results

This file contains specific lemmas about asymptotics which don't have their place in the general
theory developed in `Mathlib/Analysis/Asymptotics/Defs.lean` and
`Mathlib/Analysis/Asymptotics/Lemmas.lean`.
-/

public section

open Bornology Filter Asymptotics Set

open scoped Topology

section NormedField

/-- If `f : 𝕜 → E` is bounded in a punctured neighborhood of `a`, then `f(x) = o((x - a)⁻¹)` as
`x → a`, `x ≠ a`. -/
theorem Filter.IsBoundedUnder.isLittleO_sub_self_inv {𝕜 E : Type*} [NormedField 𝕜] [Norm E] {a : 𝕜}
    {f : 𝕜 → E} (h : IsBoundedUnder (· ≤ ·) (𝓝[≠] a) (norm ∘ f)) :
    f =o[𝓝[≠] a] fun x => (x - a)⁻¹ := by
  refine (h.isBigO_const (one_ne_zero' ℝ)).trans_isLittleO (isLittleO_const_left.2 <| Or.inr ?_)
  simp only [Function.comp_def, norm_inv]
  exact (tendsto_norm_sub_self_nhdsNE a).inv_tendsto_nhdsGT_zero

end NormedField

section NormedRing

variable {R : Type*} [NormedRing R] [NormMulClass R] {p q : ℕ}

open Bornology

theorem Asymptotics.isLittleO_pow_pow_cobounded_of_lt (hpq : p < q) :
    (· ^ p) =o[cobounded R] (· ^ q) := by
  rw [← Nat.add_sub_of_le hpq.le]
  simpa [pow_add] using (isBigO_refl (· ^ p) (cobounded R)).mul_isLittleO
    ((isLittleO_const_id_cobounded 1).pow (Nat.sub_pos_of_lt hpq))

theorem Asymptotics.isBigO_pow_pow_cobounded_of_le (hpq : p ≤ q) :
    (· ^ p) =O[cobounded R] (· ^ q) := by
  rcases hpq.eq_or_lt with rfl | h
  · exact isBigO_refl ..
  · exact (isLittleO_pow_pow_cobounded_of_lt h).isBigO

end NormedRing

section LinearOrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

theorem pow_div_pow_eventuallyEq_atTop {p q : ℕ} :
    (fun x : 𝕜 => x ^ p / x ^ q) =ᶠ[atTop] fun x => x ^ ((p : ℤ) - q) := by
  apply (eventually_gt_atTop (0 : 𝕜)).mono fun x hx => _
  intro x hx
  simp [zpow_sub₀ hx.ne']

theorem pow_div_pow_eventuallyEq_atBot {p q : ℕ} :
    (fun x : 𝕜 => x ^ p / x ^ q) =ᶠ[atBot] fun x => x ^ ((p : ℤ) - q) := by
  apply (eventually_lt_atBot (0 : 𝕜)).mono fun x hx => _
  intro x hx
  simp [zpow_sub₀ hx.ne]

theorem tendsto_pow_div_pow_atTop_atTop {p q : ℕ} (hpq : q < p) :
    Tendsto (fun x : 𝕜 => x ^ p / x ^ q) atTop atTop := by
  rw [tendsto_congr' pow_div_pow_eventuallyEq_atTop]
  apply tendsto_zpow_atTop_atTop
  lia

theorem tendsto_pow_div_pow_atTop_zero [TopologicalSpace 𝕜] [OrderTopology 𝕜] {p q : ℕ}
    (hpq : p < q) : Tendsto (fun x : 𝕜 => x ^ p / x ^ q) atTop (𝓝 0) := by
  rw [tendsto_congr' pow_div_pow_eventuallyEq_atTop]
  apply tendsto_zpow_atTop_zero
  lia

end LinearOrderedField

section NormedLinearOrderedField

variable {𝕜 : Type*} [NormedField 𝕜]

theorem Asymptotics.isLittleO_pow_pow_atTop_of_lt
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [OrderTopology 𝕜] {p q : ℕ} (hpq : p < q) :
    (fun x : 𝕜 => x ^ p) =o[atTop] fun x => x ^ q := by
  refine (isLittleO_iff_tendsto' ?_).mpr (tendsto_pow_div_pow_atTop_zero hpq)
  exact (eventually_gt_atTop 0).mono fun x hx hxq => (pow_ne_zero q hx.ne' hxq).elim

theorem Asymptotics.IsBigO.trans_tendsto_norm_atTop {α : Type*} {u v : α → 𝕜} {l : Filter α}
    (huv : u =O[l] v) (hu : Tendsto (fun x => ‖u x‖) l atTop) :
    Tendsto (fun x => ‖v x‖) l atTop := by
  rcases huv.exists_pos with ⟨c, hc, hcuv⟩
  rw [isBigOWith_iff] at hcuv
  convert! Tendsto.atTop_div_const hc (tendsto_atTop_mono' l hcuv hu)
  rw [mul_div_cancel_left₀ _ hc.ne.symm]

end NormedLinearOrderedField

section Real

theorem Asymptotics.IsEquivalent.rpow {α : Type*} {u v : α → ℝ} {l : Filter α}
    (hv : 0 ≤ v) (h : u ~[l] v) {r : ℝ} :
    u ^ r ~[l] v ^ r := by
  obtain ⟨φ, hφ, huφv⟩ := IsEquivalent.exists_eq_mul h
  rw [isEquivalent_iff_exists_eq_mul]
  have hφr : Tendsto ((fun x ↦ x ^ r) ∘ φ) l (𝓝 1) := by
    rw [← Real.one_rpow r]
    exact Tendsto.comp (Real.continuousAt_rpow_const _ _ (by left; simp)) hφ
  use (· ^ r) ∘ φ, hφr
  conv => enter [3]; change fun x ↦ φ x ^ r * v x ^ r
  filter_upwards [Tendsto.eventually_const_lt (zero_lt_one) hφ, huφv] with x hφ_pos huv'
  simp [← Real.mul_rpow (le_of_lt hφ_pos) (hv x), huv']

theorem Asymptotics.IsEquivalent.log {α : Type*} {l : Filter α} {f g : α → ℝ} (hfg : f ~[l] g)
    (g_tendsto : Tendsto g l atTop) :
    (fun n ↦ Real.log (f n)) ~[l] (fun n ↦ Real.log (g n)) := by
  have hg := g_tendsto.eventually_ne_atTop 0
  have hf := hfg.symm.tendsto_atTop g_tendsto |>.eventually_ne_atTop 0
  rw [isEquivalent_iff_tendsto_one hg] at hfg
  have := hfg.log (by simp) |>.congr' <| by
    filter_upwards [hf, hg] with n hf hg using Real.log_div hf hg
  exact IsLittleO.isEquivalent <| calc
    (fun n ↦ Real.log (f n) - Real.log (g n)) =o[l] fun _ ↦ (1 : ℝ) := by simpa
    _ =o[l] fun n ↦ Real.log (g n) := isLittleO_one_left_iff ℝ |>.mpr <|
      tendsto_norm_atTop_atTop.comp <| Real.tendsto_log_atTop.comp g_tendsto

open Finset

theorem Asymptotics.IsLittleO.sum_range {α : Type*} [NormedAddCommGroup α] {f : ℕ → α} {g : ℕ → ℝ}
    (h : f =o[atTop] g) (hg : 0 ≤ g) (h'g : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop) :
    (fun n => ∑ i ∈ range n, f i) =o[atTop] fun n => ∑ i ∈ range n, g i := by
  have A : ∀ i, ‖g i‖ = g i := fun i => Real.norm_of_nonneg (hg i)
  have B : ∀ n, ‖∑ i ∈ range n, g i‖ = ∑ i ∈ range n, g i := fun n => by
    rw [Real.norm_eq_abs, abs_sum_of_nonneg]; exact fun _ _ ↦ hg _
  apply isLittleO_iff.2 fun ε εpos => _
  intro ε εpos
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ b : ℕ, N ≤ b → ‖f b‖ ≤ ε / 2 * g b := by
    simpa only [A, eventually_atTop] using isLittleO_iff.mp h (half_pos εpos)
  have : (fun _ : ℕ => ∑ i ∈ range N, f i) =o[atTop] fun n : ℕ => ∑ i ∈ range n, g i := by
    apply isLittleO_const_left.2
    exact Or.inr (h'g.congr fun n => (B n).symm)
  filter_upwards [isLittleO_iff.1 this (half_pos εpos), Ici_mem_atTop N] with n hn Nn
  calc
    ‖∑ i ∈ range n, f i‖ = ‖(∑ i ∈ range N, f i) + ∑ i ∈ Ico N n, f i‖ := by
      rw [sum_range_add_sum_Ico _ Nn]
    _ ≤ ‖∑ i ∈ range N, f i‖ + ‖∑ i ∈ Ico N n, f i‖ := norm_add_le _ _
    _ ≤ ‖∑ i ∈ range N, f i‖ + ∑ i ∈ Ico N n, ε / 2 * g i :=
      (add_le_add le_rfl (norm_sum_le_of_le _ fun i hi => hN _ (mem_Ico.1 hi).1))
    _ ≤ ‖∑ i ∈ range N, f i‖ + ∑ i ∈ range n, ε / 2 * g i := by
      gcongr
      · exact fun i _ _ ↦ mul_nonneg (half_pos εpos).le (hg i)
      · rw [range_eq_Ico]
        exact Ico_subset_Ico zero_le le_rfl
    _ ≤ ε / 2 * ‖∑ i ∈ range n, g i‖ + ε / 2 * ∑ i ∈ range n, g i := by rw [← mul_sum]; gcongr
    _ = ε * ‖∑ i ∈ range n, g i‖ := by
      simp only [B]
      ring

theorem Asymptotics.isLittleO_sum_range_of_tendsto_zero {α : Type*} [NormedAddCommGroup α]
    {f : ℕ → α} (h : Tendsto f atTop (𝓝 0)) :
    (fun n => ∑ i ∈ range n, f i) =o[atTop] fun n => (n : ℝ) := by
  have := ((isLittleO_one_iff ℝ).2 h).sum_range fun i => zero_le_one
  simp only [sum_const, card_range, Nat.smul_one_eq_cast] at this
  exact this tendsto_natCast_atTop_atTop

/-- The Cesaro average of a converging sequence converges to the same limit. -/
theorem Filter.Tendsto.cesaro_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℕ → E}
    {l : E} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n⁻¹ : ℝ) • ∑ i ∈ range n, u i) atTop (𝓝 l) := by
  rw [← tendsto_sub_nhds_zero_iff, ← isLittleO_one_iff ℝ]
  have := Asymptotics.isLittleO_sum_range_of_tendsto_zero (tendsto_sub_nhds_zero_iff.2 h)
  apply ((isBigO_refl (fun n : ℕ => (n : ℝ)⁻¹) atTop).smul_isLittleO this).congr' _ _
  · filter_upwards [Ici_mem_atTop 1] with n npos
    have nposℝ : (0 : ℝ) < n := Nat.cast_pos.2 npos
    simp only [smul_sub, sum_sub_distrib, sum_const, card_range, sub_right_inj]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ nposℝ.ne', one_smul]
  · filter_upwards [Ici_mem_atTop 1] with n npos
    have nposℝ : (0 : ℝ) < n := Nat.cast_pos.2 npos
    rw [smul_eq_mul, inv_mul_cancel₀ nposℝ.ne']

/-- The Cesaro average of a converging sequence converges to the same limit. -/
theorem Filter.Tendsto.cesaro {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n, u i) atTop (𝓝 l) :=
  h.cesaro_smul

/-- A weighted (Toeplitz-type) generalization of `Filter.Tendsto.cesaro_smul`: if `S k → L` and
`w k ≥ 0` has total weight `∑ k < n, w k → ∞`, then the running weighted average of `S` with
respect to `w` also tends to `L`. The case `w ≡ 1` recovers `cesaro_smul`. -/
theorem Filter.Tendsto.weighted_cesaro_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℕ → E} {L : E} (hS : Tendsto S atTop (𝓝 L)) (w : ℕ → ℝ) (hw_nonneg : ∀ n, 0 ≤ w n)
    (hw_sum_top : Tendsto (fun n => ∑ k ∈ range n, w k) atTop atTop) :
    Tendsto (fun n => (∑ k ∈ range n, w k)⁻¹ • ∑ k ∈ range n, w k • S k) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hS (ε / 2) (by linarith)
  set C : ℝ := ∑ k ∈ range N, w k * ‖S k - L‖ with hC_def
  have hC_nonneg : 0 ≤ C :=
    sum_nonneg (fun k _ => mul_nonneg (hw_nonneg k) (norm_nonneg _))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hw_sum_top (max 1 (4 * C / ε)))
  refine ⟨max N N1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N N1) hn
  have hnN1 : N1 ≤ n := le_trans (le_max_right N N1) hn
  have hWbound : max 1 (4 * C / ε) ≤ ∑ k ∈ range n, w k := hN1 n hnN1
  set W : ℝ := ∑ k ∈ range n, w k with hW_def
  have hWpos : 0 < W := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hWbound)
  have hCbound : C ≤ (ε / 4) * W := by
    have h4C : 4 * C / ε ≤ W := le_trans (le_max_right _ _) hWbound
    rw [div_le_iff₀ hε] at h4C
    linarith
  rw [dist_eq_norm]
  have hrw : W⁻¹ • ∑ k ∈ range n, w k • S k - L
      = W⁻¹ • ∑ k ∈ range n, w k • (S k - L) := by
    have hL : W⁻¹ • W • L = L := by rw [smul_smul, inv_mul_cancel₀ hWpos.ne', one_smul]
    have hsum : ∑ k ∈ range n, w k • (S k - L)
        = (∑ k ∈ range n, w k • S k) - W • L := by
      simp_rw [smul_sub]
      rw [sum_sub_distrib, sum_smul]
    rw [hsum, smul_sub, hL]
  rw [hrw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hWpos)]
  have hbound : ‖∑ k ∈ range n, w k • (S k - L)‖ < ε * W := by
    have hsplit : ∑ k ∈ range n, w k • (S k - L)
        = ∑ k ∈ range N, w k • (S k - L) + ∑ k ∈ Ico N n, w k • (S k - L) := by
      rw [range_eq_Ico, range_eq_Ico]
      exact (sum_Ico_consecutive _ (Nat.zero_le N) hnN).symm
    rw [hsplit]
    have hhead : ‖∑ k ∈ range N, w k • (S k - L)‖ ≤ C := by
      calc ‖∑ k ∈ range N, w k • (S k - L)‖
          ≤ ∑ k ∈ range N, ‖w k • (S k - L)‖ := norm_sum_le _ _
        _ = ∑ k ∈ range N, w k * ‖S k - L‖ := by
            refine sum_congr rfl (fun k _ => ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg k)]
    have htail : ‖∑ k ∈ Ico N n, w k • (S k - L)‖ ≤ (ε / 2) * ∑ k ∈ Ico N n, w k := by
      calc ‖∑ k ∈ Ico N n, w k • (S k - L)‖
          ≤ ∑ k ∈ Ico N n, ‖w k • (S k - L)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Ico N n, w k * (ε / 2) := by
            refine sum_le_sum (fun k hk => ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg k)]
            have hk' : ‖S k - L‖ ≤ ε / 2 := by
              rw [← dist_eq_norm]
              exact (hN k (mem_Ico.mp hk).1).le
            nlinarith [hw_nonneg k]
        _ = (ε / 2) * ∑ k ∈ Ico N n, w k := by rw [← sum_mul]; ring
    have hIco_le : ∑ k ∈ Ico N n, w k ≤ W := by
      rw [hW_def, range_eq_Ico]
      exact sum_le_sum_of_subset_of_nonneg
        (Ico_subset_Ico_left (Nat.zero_le N)) (fun k _ _ => hw_nonneg k)
    calc ‖∑ k ∈ range N, w k • (S k - L) + ∑ k ∈ Ico N n, w k • (S k - L)‖
        ≤ ‖∑ k ∈ range N, w k • (S k - L)‖ + ‖∑ k ∈ Ico N n, w k • (S k - L)‖ :=
          norm_add_le _ _
      _ ≤ C + (ε / 2) * ∑ k ∈ Ico N n, w k := add_le_add hhead htail
      _ ≤ C + (ε / 2) * W := by
          nlinarith [mul_le_mul_of_nonneg_left hIco_le (by linarith : (0:ℝ) ≤ ε / 2)]
      _ ≤ (ε / 4) * W + (ε / 2) * W := by linarith
      _ < ε * W := by nlinarith [hWpos]
  calc W⁻¹ * ‖∑ k ∈ range n, w k • (S k - L)‖
      < W⁻¹ * (ε * W) := mul_lt_mul_of_pos_left hbound (inv_pos.mpr hWpos)
    _ = ε := by field_simp

/-- Real-valued version of `Filter.Tendsto.weighted_cesaro_smul`. -/
theorem Filter.Tendsto.weighted_cesaro {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l))
    (w : ℕ → ℝ) (hw_nonneg : ∀ n, 0 ≤ w n)
    (hw_sum_top : Tendsto (fun n => ∑ k ∈ range n, w k) atTop atTop) :
    Tendsto (fun n => (∑ k ∈ range n, w k)⁻¹ * ∑ k ∈ range n, w k * u k) atTop (𝓝 l) :=
  h.weighted_cesaro_smul w hw_nonneg hw_sum_top

end Real

section NormedLinearOrderedField

variable {R : Type*} [NormedField R] [LinearOrder R] [IsStrictOrderedRing R]
  [OrderTopology R] [FloorRing R]

theorem Asymptotics.isEquivalent_nat_floor :
    (fun (x : R) ↦ ↑⌊x⌋₊) ~[atTop] (fun x ↦ x) :=
  isEquivalent_of_tendsto_one tendsto_nat_floor_div_atTop

theorem Asymptotics.isEquivalent_nat_ceil :
    (fun (x : R) ↦ ↑⌈x⌉₊) ~[atTop] (fun x ↦ x) :=
  isEquivalent_of_tendsto_one tendsto_nat_ceil_div_atTop

end NormedLinearOrderedField

section boundedRange

/-!
## Bounded Range versus `IsBigO` Asymptotics

For a continuous function `f` into a seminormed space, having bounded range is equivalent to being
`O(1)` along the cocompact filter (`Continuous.isBounded_range_iff_isBigO`). On an unbounded linear
order whose order topology has compact intervals, this means being `O(1)` along both `atTop` and
`atBot` (`Continuous.isBounded_range_iff_isBigO_atTop_atBot`). For an even function a single `O(1)`
bound along `atTop` already suffices (`Continuous.isBounded_range_iff_isBigO_atTop_of_even`).
-/

variable
  {E : Type*} [SeminormedAddCommGroup E]
  {D : Type*} [TopologicalSpace D]
  {β : Type*} [TopologicalSpace β] [LinearOrder β] [OrderClosedTopology β] [CompactIccSpace β]
    [NoMaxOrder β] [NoMinOrder β]

/--
A continuous function `f` has bounded range if and only if it is `O(1)` with respect to the
cocompact filter.
-/
theorem Continuous.isBounded_range_iff_isBigO {f : D → E} (hf : Continuous f) :
    IsBounded (range f) ↔ f =O[cocompact D] (1 : D → ℝ) := by
  constructor <;> intro h
  · rw [isBounded_iff_forall_norm_le] at h
    obtain ⟨c, hc⟩ := h
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] at hc
    rw [isBigO_iff]
    use c
    apply Eventually.of_forall
    simpa using hc
  · simp_rw [isBigO_iff, Filter.Eventually, Filter.mem_cocompact] at h
    simp only [Pi.one_apply, norm_one, mul_one] at h
    obtain ⟨c, t, hcompact, h⟩ := h
    rw [← Set.image_union_image_compl_eq_range (s := t)]
    apply IsBounded.union
    · apply (IsCompact.image hcompact hf).isBounded
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨c, fun x hx ↦ ?_⟩
      rw [Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa using mem_of_mem_of_subset hy h

/--
A continuous function `f` on an unbounded linear order with compact intervals has bounded range if
and only if it is `O(1)` at both `atTop` and `atBot`.
-/
theorem Continuous.isBounded_range_iff_isBigO_atTop_atBot {f : β → E} (hf : Continuous f) :
    IsBounded (range f) ↔ f =O[atTop] (1 : β → ℝ) ∧ f =O[atBot] (1 : β → ℝ) := by
  rw [hf.isBounded_range_iff_isBigO, cocompact_eq_atBot_atTop, isBigO_sup, and_comm]

/-- A continuous even function has bounded range if and only if `f =O[atTop] 1`. -/
theorem Continuous.isBounded_range_iff_isBigO_atTop_of_even [AddCommGroup β] [IsOrderedAddMonoid β]
    {f : β → E} (hf : Continuous f) (heven : Function.Even f) :
    IsBounded (range f) ↔ f =O[atTop] (1 : β → ℝ) :=
  ⟨fun h ↦ (hf.isBounded_range_iff_isBigO_atTop_atBot.mp h).1,
   fun h ↦ hf.isBounded_range_iff_isBigO_atTop_atBot.mpr
     ⟨h, by simpa only [← neg_atTop, ← Filter.map_neg, isBigO_map, Function.comp_def, heven.eq]⟩⟩

end boundedRange
