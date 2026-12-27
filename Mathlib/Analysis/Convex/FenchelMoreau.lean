/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fenchel–Moreau duality and convex subdifferentials

This file develops Fenchel conjugate duality and basic subdifferential theory for
extended-real-valued functions `f : E → EReal` on real topological vector spaces.

## Main definitions

* `realEpigraph f`: The real epigraph `{(x, t) : E × ℝ | f x ≤ (t : EReal)}` of `f : E → EReal`.
* `fenchelConjugate f l`: The Fenchel conjugate `f*(l) = ⨆ x : E, (l x : EReal) - f x` for a
  continuous linear functional `l : E →L[ℝ] ℝ`.
* `fenchelBiconjugate f x`: The Fenchel biconjugate
  `f**(x) = ⨆ l : E →L[ℝ] ℝ, (l x : EReal) - fenchelConjugate f l`.
* `fenchelSubdiff f x`: The convex subdifferential
  `∂f(x) = {l : E →L[ℝ] ℝ | ∀ y, f x + l (y - x) ≤ f y}`.

## Main results

* `isClosed_realEpigraph_of_lowerSemicontinuous`: Lower semicontinuity implies that
  `realEpigraph f` is closed.
* `fenchelYoung_le`: The Fenchel–Young inequality `l x ≤ f x + f*(l)`.
* `fenchelBiconjugate_le`: Unconditional inequality `f**(x) ≤ f x`.
* `convex_realEpigraph_fenchelConjugate`: The real epigraph of `fenchelConjugate f` is convex.
* `fenchelBiconjugate_eq`: The **Fenchel–Moreau theorem** (closed proper case, cf. Rockafellar,
  Corollary 12.2.1, generalized to any real locally convex space): if `f : E → EReal` has a convex
  real epigraph, is lower semicontinuous, and never attains `⊥`, then `fenchelBiconjugate f x = f x`
  for all `x : E` (including `f ≡ ⊤` and points outside the effective domain).
* `mem_fenchelSubdiff_iff_conjugate_eq` and `mem_fenchelSubdiff_iff_add_eq`: Characterization of
  the subdifferential via equality in the Fenchel–Young inequality ((a) ⇔ (d) of Rockafellar,
  Theorem 23.5).
* `exists_mem_fenchelSubdiff_of_eventually_le` and `exists_mem_fenchelSubdiff_of_continuousAt`:
  Existence of continuous subgradients on general topological vector spaces under a local real
  upper bound or continuity.
* `exists_mem_fenchelSubdiff_of_mem_interior`: On finite-dimensional real normed spaces, the
  subdifferential is nonempty at every interior point of the effective domain (the `int(dom f)`
  case of Rockafellar, Theorem 23.4).
* `fenchelMoreau_real`: One-dimensional Fenchel–Moreau duality on `ℝ`.

## References

* {cite "rockafellar1970"}[R. T. Rockafellar, _Convex Analysis_], Corollary 12.2.1 and
  Theorems 23.4–23.5
-/

@[expose] public section

open scoped Topology

section Epigraph

/-- The real epigraph `{(x, t) : E × ℝ | f x ≤ (t : EReal)}` of an extended-real-valued function
`f : E → EReal`. -/
def realEpigraph {E : Type*} (f : E → EReal) : Set (E × ℝ) :=
  {p | f p.1 ≤ (p.2 : EReal)}

/-- Membership characterization of `realEpigraph f`. -/
@[simp]
lemma mem_realEpigraph_iff {E : Type*} {f : E → EReal} {p : E × ℝ} :
    p ∈ realEpigraph f ↔ f p.1 ≤ (p.2 : EReal) :=
  Iff.rfl

/-- If `f : E → EReal` is lower semicontinuous, then its real epigraph `realEpigraph f` is
closed. -/
lemma isClosed_realEpigraph_of_lowerSemicontinuous {E : Type*} [TopologicalSpace E]
    {f : E → EReal} (hf : LowerSemicontinuous f) :
    IsClosed (realEpigraph f) := by
  have hpre : realEpigraph f = (Prod.map id Real.toEReal) ⁻¹' {p : E × EReal | f p.1 ≤ p.2} := rfl
  rw [hpre]
  exact hf.isClosed_epigraph.preimage (continuous_id.prodMap continuous_coe_real_ereal)

/-- If `f : E → EReal` has a convex real epigraph and never attains `⊥`, then
`fun x ↦ (f x).toReal` is convex on the effective domain `{x | f x < ⊤}`. -/
lemma convexOn_toReal_of_convex_realEpigraph {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} (hconv : Convex ℝ (realEpigraph f)) (hbot : ∀ x : E, f x ≠ ⊥) :
    ConvexOn ℝ {x : E | f x < ⊤} (fun x ↦ (f x).toReal) := by
  have hstep : ∀ ⦃x⦄, f x < ⊤ → ∀ ⦃y⦄, f y < ⊤ → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ ((a * (f x).toReal + b * (f y).toReal : ℝ) : EReal) := by
    intro x hx y hy a b ha hb hab
    have hx_mem : (x, (f x).toReal) ∈ realEpigraph f := EReal.le_coe_toReal hx.ne
    have hy_mem : (y, (f y).toReal) ∈ realEpigraph f := EReal.le_coe_toReal hy.ne
    have hmem := hconv hx_mem hy_mem ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, mem_realEpigraph_iff, smul_eq_mul] at hmem
    exact hmem
  refine ⟨fun x hx y hy a b ha hb hab ↦ (hstep hx hy ha hb hab).trans_lt (EReal.coe_lt_top _),
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle := EReal.toReal_le_toReal (hstep hx hy ha hb hab) (hbot _) (EReal.coe_ne_top _)
  simpa only [EReal.toReal_coe, smul_eq_mul] using hle

end Epigraph

section FenchelConjugate

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- The Fenchel conjugate (Legendre–Fenchel transform) of `f : E → EReal` at a continuous linear
functional `l : E →L[ℝ] ℝ`, defined as `f*(l) = ⨆ x : E, (l x : EReal) - f x`. -/
noncomputable def fenchelConjugate (f : E → EReal) (l : E →L[ℝ] ℝ) : EReal :=
  ⨆ x : E, (l x : EReal) - f x

/-- The Fenchel biconjugate of `f : E → EReal` at `x : E`, defined as
`f**(x) = ⨆ l : E →L[ℝ] ℝ, (l x : EReal) - fenchelConjugate f l`. -/
noncomputable def fenchelBiconjugate (f : E → EReal) (x : E) : EReal :=
  ⨆ l : E →L[ℝ] ℝ, (l x : EReal) - fenchelConjugate f l

/-- Pointwise lower bound for the Fenchel conjugate: `(l x : EReal) - f x ≤ fenchelConjugate f l`.
-/
lemma le_fenchelConjugate (f : E → EReal) (l : E →L[ℝ] ℝ) (x : E) :
    (l x : EReal) - f x ≤ fenchelConjugate f l :=
  le_iSup (fun y : E ↦ (l y : EReal) - f y) x

/-- Characterization of upper bounds on the Fenchel conjugate. -/
lemma fenchelConjugate_le_iff {f : E → EReal} {l : E →L[ℝ] ℝ} {c : EReal} :
    fenchelConjugate f l ≤ c ↔ ∀ x : E, (l x : EReal) - f x ≤ c :=
  iSup_le_iff

/-- If `f` is not identically `⊤`, then its Fenchel conjugate never attains `⊥`. -/
lemma fenchelConjugate_ne_bot {f : E → EReal} (hne : ∃ x₀ : E, f x₀ < ⊤) (l : E →L[ℝ] ℝ) :
    fenchelConjugate f l ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hlt : (⊥ : EReal) < (l x₀ : EReal) - f x₀ := by
    rw [bot_lt_iff_ne_bot, sub_eq_add_neg, EReal.add_ne_bot_iff]
    exact ⟨EReal.coe_ne_bot _, mt EReal.neg_eq_bot_iff.mp hx₀.ne⟩
  exact (hlt.trans_le (le_fenchelConjugate f l x₀)).ne'

/-- **Fenchel–Young inequality**: `(l x : EReal) ≤ f x + fenchelConjugate f l` whenever `f x ≠ ⊥`
and the sum avoids the indeterminate form `⊤ + ⊥` (i.e. `f x ≠ ⊤ ∨ fenchelConjugate f l ≠ ⊥`). -/
lemma fenchelYoung_le {f : E → EReal} {x : E} {l : E →L[ℝ] ℝ}
    (hx : f x ≠ ⊥) (h : f x ≠ ⊤ ∨ fenchelConjugate f l ≠ ⊥) :
    (l x : EReal) ≤ f x + fenchelConjugate f l := by
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (Or.inl hx) h).mp (le_fenchelConjugate f l x)

/-- The Fenchel biconjugate is unconditionally bounded above by `f`:
`fenchelBiconjugate f x ≤ f x`. -/
lemma fenchelBiconjugate_le (f : E → EReal) (x : E) :
    fenchelBiconjugate f x ≤ f x := by
  refine iSup_le fun l ↦ ?_
  cases hfx : f x with
  | bot =>
    have h := le_fenchelConjugate f l x
    rw [hfx, EReal.coe_sub_bot, top_le_iff] at h
    rw [h, EReal.sub_top]
  | top => exact le_top
  | coe r =>
    have h := le_fenchelConjugate f l x
    rw [hfx] at h
    rw [EReal.sub_le_iff_le_add (Or.inr (EReal.coe_ne_top r)) (Or.inr (EReal.coe_ne_bot r)),
      add_comm]
    exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot r))
      (Or.inl (EReal.coe_ne_top r))).mp h

/-- Fenchel conjugation is order-reversing: if `f ≤ g` then
`fenchelConjugate g ≤ fenchelConjugate f`. -/
lemma fenchelConjugate_anti {f g : E → EReal} (hfg : f ≤ g) :
    fenchelConjugate g ≤ fenchelConjugate f := fun _ ↦
  iSup_mono fun x ↦ EReal.sub_le_sub le_rfl (hfg x)

/-- The Fenchel biconjugate is monotone: if `f ≤ g` then
`fenchelBiconjugate f ≤ fenchelBiconjugate g`. -/
lemma fenchelBiconjugate_mono {f g : E → EReal} (hfg : f ≤ g) :
    fenchelBiconjugate f ≤ fenchelBiconjugate g := fun _ ↦
  iSup_mono fun l ↦ EReal.sub_le_sub le_rfl (fenchelConjugate_anti hfg l)

/-- The real epigraph of the Fenchel conjugate `fenchelConjugate f` is convex (being a pointwise
supremum of affine functions on `E →L[ℝ] ℝ`). -/
lemma convex_realEpigraph_fenchelConjugate (f : E → EReal) :
    Convex ℝ (realEpigraph (fenchelConjugate f)) := by
  intro ⟨l₁, t₁⟩ h₁ ⟨l₂, t₂⟩ h₂ a b ha hb hab
  rw [mem_realEpigraph_iff] at h₁ h₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, mem_realEpigraph_iff, fenchelConjugate_le_iff]
  intro x
  cases hfx : f x with
  | top =>
    rw [EReal.sub_top]
    exact bot_le
  | bot =>
    have hx₁ : (l₁ x : EReal) - f x ≤ (t₁ : EReal) := (le_fenchelConjugate f l₁ x).trans h₁
    rw [hfx, EReal.coe_sub_bot] at hx₁
    exact absurd (top_le_iff.mp hx₁) (EReal.coe_ne_top t₁)
  | coe r =>
    have hx₁ : (l₁ x : EReal) - f x ≤ (t₁ : EReal) := (le_fenchelConjugate f l₁ x).trans h₁
    have hx₂ : (l₂ x : EReal) - f x ≤ (t₂ : EReal) := (le_fenchelConjugate f l₂ x).trans h₂
    rw [hfx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hx₁ hx₂
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hm₁ : a * (l₁ x - r) ≤ a * t₁ := mul_le_mul_of_nonneg_left hx₁ ha
    have hm₂ : b * (l₂ x - r) ≤ b * t₂ := mul_le_mul_of_nonneg_left hx₂ hb
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [mul_sub] at hm₁ hm₂
    have hmul_r : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith

end FenchelConjugate

section FenchelMoreau

/-- Decomposition of a continuous linear functional `L : E × ℝ →L[ℝ] ℝ` into its horizontal and
vertical components. -/
private lemma apply_prod_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (L : E × ℝ →L[ℝ] ℝ) (x : E) (t : ℝ) :
    L (x, t) = L.comp (.inl ℝ E ℝ) x + t * L (0, 1) := by
  have h : (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one, zero_add]
  rw [h, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]

/-- A strict separating functional `L` between `(x, a)` and `realEpigraph f` with positive vertical
slope `0 < L (0, 1)` yields a dual vector `l : E →L[ℝ] ℝ` with
`fenchelConjugate f l ≤ ((l x - a : ℝ) : EReal)`. -/
private lemma exists_conjugate_le_of_sep_pos
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f : E → EReal} (hbot : ∀ y : E, f y ≠ ⊥)
    {L : E × ℝ →L[ℝ] ℝ} {b : ℝ} {x : E} {a : ℝ}
    (hα : 0 < L (0, 1)) (hLx : L (x, a) < b) (hLepi : ∀ p ∈ realEpigraph f, b < L p) :
    ∃ l : E →L[ℝ] ℝ, fenchelConjugate f l ≤ ((l x - a : ℝ) : EReal) := by
  set α : ℝ := L (0, 1)
  set u : E →L[ℝ] ℝ := L.comp (.inl ℝ E ℝ)
  refine ⟨(-α⁻¹) • u, fenchelConjugate_le_iff.mpr fun y ↦ ?_⟩
  cases hfy : f y with
  | bot => exact absurd hfy (hbot y)
  | top =>
    rw [EReal.sub_top]
    exact bot_le
  | coe t =>
    have hyt_mem : (y, t) ∈ realEpigraph f := by
      rw [mem_realEpigraph_iff]
      exact hfy.le
    have hlt : L (x, a) < L (y, t) := hLx.trans (hLepi (y, t) hyt_mem)
    rw [apply_prod_eq L x a, apply_prod_eq L y t] at hlt
    change u x + a * α < u y + t * α at hlt
    have hmul : α⁻¹ * (u x + a * α) < α⁻¹ * (u y + t * α) :=
      mul_lt_mul_of_pos_left hlt (inv_pos.mpr hα)
    have h1 : α⁻¹ * (u x + a * α) = α⁻¹ * u x + a := by
      rw [mul_add, mul_left_comm α⁻¹ a α, inv_mul_cancel₀ hα.ne', mul_one]
    have h2 : α⁻¹ * (u y + t * α) = α⁻¹ * u y + t := by
      rw [mul_add, mul_left_comm α⁻¹ t α, inv_mul_cancel₀ hα.ne', mul_one]
    rw [h1, h2] at hmul
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    simp only [smul_apply, smul_eq_mul, neg_mul]
    linarith

/-- At any point `x` in the effective domain (`f x < ⊤`) and any real `a < f x`, epigraph
separation produces a continuous linear functional `l : E →L[ℝ] ℝ` with
`fenchelConjugate f l ≤ ((l x - a : ℝ) : EReal)`. -/
lemma exists_conjugate_le_of_lt_of_lt_top
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal} (hconv : Convex ℝ (realEpigraph f)) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ y : E, f y ≠ ⊥) {x : E} (hx : f x < ⊤) {a : ℝ} (ha : (a : EReal) < f x) :
    ∃ l : E →L[ℝ] ℝ, fenchelConjugate f l ≤ ((l x - a : ℝ) : EReal) := by
  have hnot : (x, a) ∉ realEpigraph f := fun h ↦ not_le_of_gt ha h
  obtain ⟨L, b, hLx, hLepi⟩ :=
    geometric_hahn_banach_point_closed hconv
      (isClosed_realEpigraph_of_lowerSemicontinuous hlsc) hnot
  set r : ℝ := (f x).toReal
  have hfx : (r : EReal) = f x := EReal.coe_toReal hx.ne (hbot x)
  have hxr_mem : (x, r) ∈ realEpigraph f := by
    rw [mem_realEpigraph_iff]
    exact hfx.ge
  have har : a < r := by
    rw [← hfx, EReal.coe_lt_coe_iff] at ha
    exact ha
  have hlt : L (x, a) < L (x, r) := hLx.trans (hLepi (x, r) hxr_mem)
  rw [apply_prod_eq L x a, apply_prod_eq L x r] at hlt
  have hα : 0 < L (0, 1) := lt_of_not_ge fun hle ↦ by
    have hprod : (r - a) * L (0, 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr har).le hle
    rw [sub_mul] at hprod
    linarith
  exact exists_conjugate_le_of_sep_pos hbot hα hLx hLepi

/-- **Fenchel–Moreau theorem** (closed case, cf. Rockafellar, Corollary 12.2.1, in any real locally
convex topological vector space `E`): if `f : E → EReal` has a convex real epigraph, is lower
semicontinuous, and never attains `⊥`, then `fenchelBiconjugate f x = f x` for every `x : E`
(including `f ≡ ⊤` and points where `f x = ⊤`). -/
theorem fenchelBiconjugate_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal} (hconv : Convex ℝ (realEpigraph f)) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ y : E, f y ≠ ⊥) (x : E) :
    fenchelBiconjugate f x = f x := by
  by_cases hne : ∃ x₀ : E, f x₀ < ⊤
  · refine le_antisymm (fenchelBiconjugate_le f x) ?_
    rw [← EReal.ge_of_forall_gt_iff_ge]
    intro a ha
    have hnot : (x, a) ∉ realEpigraph f := fun h ↦ not_le_of_gt ha h
    obtain ⟨L, b, hLx, hLepi⟩ :=
      geometric_hahn_banach_point_closed hconv
        (isClosed_realEpigraph_of_lowerSemicontinuous hlsc) hnot
    obtain ⟨x₀, hx₀⟩ := hne
    set r₀ : ℝ := (f x₀).toReal
    have hfx₀ : (r₀ : EReal) = f x₀ := EReal.coe_toReal hx₀.ne (hbot x₀)
    set α : ℝ := L (0, 1)
    set u : E →L[ℝ] ℝ := L.comp (.inl ℝ E ℝ)
    have hα_nonneg : 0 ≤ α := le_of_not_gt fun hα_neg ↦ by
      have hpos : 0 < -α := neg_pos.mpr hα_neg
      set t : ℝ := max 0 ((u x₀ + r₀ * α - b) / (-α)) + 1
      have ht_nonneg : 0 ≤ t := add_nonneg (le_max_left _ _) zero_le_one
      have ht_gt : (u x₀ + r₀ * α - b) / (-α) < t :=
        lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
      have hmem : (x₀, r₀ + t) ∈ realEpigraph f := by
        rw [mem_realEpigraph_iff, ← hfx₀, EReal.coe_le_coe_iff]
        linarith
      have hgt : b < L (x₀, r₀ + t) := hLepi (x₀, r₀ + t) hmem
      rw [apply_prod_eq L x₀ (r₀ + t)] at hgt
      change b < u x₀ + (r₀ + t) * α at hgt
      have hmul : u x₀ + r₀ * α - b < t * (-α) := (div_lt_iff₀ hpos).mp ht_gt
      rw [add_mul] at hgt
      rw [mul_neg] at hmul
      linarith
    rcases hα_nonneg.lt_or_eq with hα_pos | hα_zero
    · obtain ⟨l, hl⟩ := exists_conjugate_le_of_sep_pos hbot hα_pos hLx hLepi
      calc (a : EReal)
          = ((l x - (l x - a) : ℝ) : EReal) := by rw [sub_sub_cancel]
        _ = (l x : EReal) - ((l x - a : ℝ) : EReal) := by rw [EReal.coe_sub]
        _ ≤ (l x : EReal) - fenchelConjugate f l := EReal.sub_le_sub le_rfl hl
        _ ≤ fenchelBiconjugate f x :=
            le_iSup (fun l' : E →L[ℝ] ℝ ↦ (l' x : EReal) - fenchelConjugate f l') l
    · have hα0 : α = 0 := hα_zero.symm
      have ha₀ : ((r₀ - 1 : ℝ) : EReal) < f x₀ := by
        rw [← hfx₀, EReal.coe_lt_coe_iff]
        exact sub_one_lt r₀
      obtain ⟨l₀, hl₀⟩ := exists_conjugate_le_of_lt_of_lt_top hconv hlsc hbot hx₀ ha₀
      set c₀ : ℝ := l₀ x₀ - (r₀ - 1)
      have hux_lt : u x < b := by
        have h := hLx
        rw [apply_prod_eq L x a] at h
        have h' : u x + a * α < b := h
        rw [hα0, mul_zero, add_zero] at h'
        exact h'
      set t : ℝ := max 0 ((a + c₀ - l₀ x) / (b - u x))
      have ht_nonneg : 0 ≤ t := le_max_left _ _
      have ht_ge : a + c₀ - l₀ x ≤ t * (b - u x) :=
        (div_le_iff₀ (sub_pos.mpr hux_lt)).mp (le_max_right _ _)
      set l : E →L[ℝ] ℝ := l₀ - t • u
      have hconj_le : fenchelConjugate f l ≤ ((c₀ - t * b : ℝ) : EReal) := by
        rw [fenchelConjugate_le_iff]
        intro y
        cases hfy : f y with
        | bot => exact absurd hfy (hbot y)
        | top =>
          rw [EReal.sub_top]
          exact bot_le
        | coe r =>
          have hy_mem : (y, r) ∈ realEpigraph f := by
            rw [mem_realEpigraph_iff]
            exact hfy.le
          have hby : b < u y := by
            have h := hLepi (y, r) hy_mem
            rw [apply_prod_eq L y r] at h
            have h' : b < u y + r * α := h
            rw [hα0, mul_zero, add_zero] at h'
            exact h'
          have htb : t * b ≤ t * u y := mul_le_mul_of_nonneg_left hby.le ht_nonneg
          have hl₀_y : l₀ y - r ≤ c₀ := by
            have h := (le_fenchelConjugate f l₀ y).trans hl₀
            rw [hfy, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
            exact h
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          have hly : l y = l₀ y - t * u y := by
            simp only [l, sub_apply, smul_apply, smul_eq_mul]
          linarith
      have ha_le : a ≤ l x - (c₀ - t * b) := by
        have hlx : l x = l₀ x - t * u x := by
          simp only [l, sub_apply, smul_apply, smul_eq_mul]
        rw [mul_sub] at ht_ge
        linarith
      calc (a : EReal)
          ≤ ((l x - (c₀ - t * b) : ℝ) : EReal) := EReal.coe_le_coe ha_le
        _ = (l x : EReal) - ((c₀ - t * b : ℝ) : EReal) := by rw [EReal.coe_sub]
        _ ≤ (l x : EReal) - fenchelConjugate f l := EReal.sub_le_sub le_rfl hconj_le
        _ ≤ fenchelBiconjugate f x :=
            le_iSup (fun l' : E →L[ℝ] ℝ ↦ (l' x : EReal) - fenchelConjugate f l') l
  · push Not at hne
    have hall : ∀ y : E, f y = ⊤ := fun y ↦ top_le_iff.mp (hne y)
    have hconj0 : fenchelConjugate f 0 = ⊥ := by
      refine le_antisymm ?_ bot_le
      rw [fenchelConjugate_le_iff]
      intro y
      rw [hall y, EReal.sub_top]
    rw [hall x]
    refine le_antisymm le_top ?_
    have h0 := le_iSup (fun l' : E →L[ℝ] ℝ ↦ (l' x : EReal) - fenchelConjugate f l') 0
    rwa [hconj0, EReal.coe_sub_bot] at h0

end FenchelMoreau

section FenchelSubdiff

/-- The convex subdifferential of `f : E → EReal` at `x : E`, consisting of all continuous linear
functionals `l : E →L[ℝ] ℝ` such that `f x + l (y - x) ≤ f y` for every `y : E`. -/
def fenchelSubdiff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (f : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {l | ∀ y : E, f x + (l (y - x) : EReal) ≤ f y}

/-- Membership characterization of `fenchelSubdiff f x`. -/
@[simp]
lemma mem_fenchelSubdiff_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f : E → EReal} {x : E} {l : E →L[ℝ] ℝ} :
    l ∈ fenchelSubdiff f x ↔ ∀ y : E, f x + (l (y - x) : EReal) ≤ f y :=
  Iff.rfl

/-- **Fermat's rule**: `0 ∈ fenchelSubdiff f x` if and only if `x` is a global minimizer of `f`. -/
lemma zero_mem_fenchelSubdiff_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f : E → EReal} {x : E} :
    (0 : E →L[ℝ] ℝ) ∈ fenchelSubdiff f x ↔ ∀ y : E, f x ≤ f y := by
  simp only [mem_fenchelSubdiff_iff, zero_apply, EReal.coe_zero, add_zero]

/-- **Rockafellar Theorem 23.5 ((a) ⇔ (d))** (conjugate equality form): For any `f : E → EReal`,
`x : E`, and `l : E →L[ℝ] ℝ`, `l ∈ fenchelSubdiff f x` if and only if
`fenchelConjugate f l = (l x : EReal) - f x`. -/
theorem mem_fenchelSubdiff_iff_conjugate_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f : E → EReal} {x : E} {l : E →L[ℝ] ℝ} :
    l ∈ fenchelSubdiff f x ↔ fenchelConjugate f l = (l x : EReal) - f x := by
  cases hfx : f x with
  | bot =>
    have htop : fenchelConjugate f l = ⊤ := by
      refine top_le_iff.mp ?_
      have h := le_fenchelConjugate f l x
      rwa [hfx, EReal.coe_sub_bot] at h
    simp only [mem_fenchelSubdiff_iff, hfx, EReal.coe_sub_bot, htop, iff_true]
    intro y
    rw [EReal.bot_add (l (y - x) : EReal)]
    exact bot_le
  | top =>
    simp only [mem_fenchelSubdiff_iff, hfx, EReal.top_add_coe, top_le_iff, EReal.sub_top]
    constructor
    · intro hall
      refine le_antisymm ?_ bot_le
      rw [fenchelConjugate_le_iff]
      intro y
      rw [hall y, EReal.sub_top]
    · intro hbot y
      by_contra hne
      have hle : (l y : EReal) - f y ≤ ⊥ := (le_fenchelConjugate f l y).trans_eq hbot
      cases hfy : f y with
      | top => exact hne hfy
      | bot =>
        rw [hfy, EReal.coe_sub_bot] at hle
        exact absurd hle (not_le_of_gt bot_lt_top)
      | coe t =>
        rw [hfy, ← EReal.coe_sub] at hle
        exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
  | coe r =>
    constructor
    · intro hl
      have hge : (l x : EReal) - (r : EReal) ≤ fenchelConjugate f l := by
        simpa only [hfx] using le_fenchelConjugate f l x
      refine le_antisymm ?_ hge
      rw [fenchelConjugate_le_iff]
      intro y
      cases hfy : f y with
      | top =>
        rw [EReal.sub_top]
        exact bot_le
      | bot =>
        have hy := hl y
        rw [hfx, hfy, map_sub, ← EReal.coe_add] at hy
        exact absurd hy (not_le_of_gt (EReal.bot_lt_coe _))
      | coe t =>
        have hy := hl y
        rw [hfx, hfy, map_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
        rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    · intro heq y
      rw [hfx]
      cases hfy : f y with
      | top => exact le_top
      | bot =>
        have hy : (l y : EReal) - f y ≤ (l x : EReal) - (r : EReal) :=
          (le_fenchelConjugate f l y).trans_eq heq
        rw [hfy, EReal.coe_sub_bot, ← EReal.coe_sub] at hy
        exact absurd (top_le_iff.mp hy) (EReal.coe_ne_top _)
      | coe t =>
        have hy : (l y : EReal) - f y ≤ (l x : EReal) - (r : EReal) :=
          (le_fenchelConjugate f l y).trans_eq heq
        rw [hfy, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hy
        rw [map_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith

/-- **Rockafellar Theorem 23.5 ((a) ⇔ (d))** (Fenchel–Young equality form): At any point `x` where
`f x` is finite, `l ∈ fenchelSubdiff f x` if and only if
`f x + fenchelConjugate f l = (l x : EReal)`. -/
theorem mem_fenchelSubdiff_iff_add_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {f : E → EReal} {x : E} (hx_bot : f x ≠ ⊥) (hx_top : f x ≠ ⊤) {l : E →L[ℝ] ℝ} :
    l ∈ fenchelSubdiff f x ↔ f x + fenchelConjugate f l = (l x : EReal) := by
  rw [mem_fenchelSubdiff_iff_conjugate_eq]
  set r : ℝ := (f x).toReal
  have hfx : f x = (r : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  rw [hfx]
  constructor
  · intro h
    rw [h, add_comm, EReal.sub_add_cancel]
  · intro h
    rw [← h, EReal.add_sub_cancel_left]

/-- Existence of a continuous subgradient on any real topological vector space: if `realEpigraph f`
is convex, `f` never attains `⊥`, and `f` is eventually bounded above by some real `M` near `x`,
then `fenchelSubdiff f x` is nonempty. -/
theorem exists_mem_fenchelSubdiff_of_eventually_le
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → EReal} (hconv : Convex ℝ (realEpigraph f)) (hbot : ∀ y : E, f y ≠ ⊥)
    {x : E} (hbdd : ∃ M : ℝ, ∀ᶠ y in 𝓝 x, f y ≤ (M : EReal)) :
    (fenchelSubdiff f x).Nonempty := by
  obtain ⟨M, hM⟩ := hbdd
  have hx : f x < ⊤ := (hM.self_of_nhds).trans_lt (EReal.coe_lt_top M)
  obtain ⟨U, hU, hUM⟩ := Filter.Eventually.exists_mem hM
  set r : ℝ := (f x).toReal
  have hfx : (r : EReal) = f x := EReal.coe_toReal hx.ne (hbot x)
  have hW_sub : interior U ×ˢ Set.Ioi M ⊆ realEpigraph f := by
    intro p hp
    rw [mem_realEpigraph_iff]
    exact (hUM p.1 (interior_subset hp.1)).trans (EReal.coe_le_coe (le_of_lt hp.2))
  have h_int_ne : (interior (realEpigraph f)).Nonempty :=
    ⟨(x, M + 1), interior_maximal hW_sub (isOpen_interior.prod isOpen_Ioi)
      ⟨mem_interior_iff_mem_nhds.mpr hU, lt_add_one M⟩⟩
  have hx_not_int : (x, r) ∉ interior (realEpigraph f) := by
    intro hmem
    have hnhds : realEpigraph f ∈ 𝓝 (x, r) := mem_interior_iff_mem_nhds.mp hmem
    have hpre : (fun t : ℝ ↦ (x, t)) ⁻¹' realEpigraph f ∈ 𝓝 r :=
      (Continuous.prodMk_right x).continuousAt.preimage_mem_nhds hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have hhalf_mem : r - ε / 2 ∈ Metric.ball r ε := by
      have hsub : (r - ε / 2) - r = -(ε / 2) := by ring
      rw [Metric.mem_ball, Real.dist_eq, hsub, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hepi : (x, r - ε / 2) ∈ realEpigraph f := hball hhalf_mem
    rw [mem_realEpigraph_iff, ← hfx, EReal.coe_le_coe_iff] at hepi
    linarith
  obtain ⟨L, hLne, hLmax⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hconv hx_not_int h_int_ne
  set α : ℝ := L (0, 1)
  set u : E →L[ℝ] ℝ := L.comp (.inl ℝ E ℝ)
  have hα_nonpos : α ≤ 0 := by
    have hmem : (x, r + 1) ∈ realEpigraph f := by
      rw [mem_realEpigraph_iff, ← hfx, EReal.coe_le_coe_iff]
      linarith
    have hle : L (x, r + 1) ≤ L (x, r) := hLmax (x, r + 1) hmem
    rw [apply_prod_eq L x (r + 1), apply_prod_eq L x r] at hle
    change u x + (r + 1) * α ≤ u x + r * α at hle
    rw [add_mul, one_mul] at hle
    linarith
  have hα_neg : α < 0 := lt_of_le_of_ne hα_nonpos fun hα0 ↦ hLne <| by
    have hu_zero : ∀ z : E, u z = 0 := by
      intro z
      have hcont_z : Continuous (fun s : ℝ ↦ x + s • z) :=
        continuous_add.comp (continuous_const.prodMk
          (continuous_smul.comp (continuous_id.prodMk continuous_const)))
      have hpre : (fun s : ℝ ↦ x + s • z) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
        have hU0 : U ∈ 𝓝 ((fun s : ℝ ↦ x + s • z) 0) := by
          simpa only [zero_smul, add_zero] using hU
        exact hcont_z.continuousAt.preimage_mem_nhds hU0
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
      have hpos_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
        linarith
      have hneg_mem : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
        linarith
      have hle_of_mem : ∀ y ∈ U, u y ≤ u x := fun y hy ↦ by
        have hle := hLmax (y, M) (hUM y hy)
        rw [apply_prod_eq L y M, apply_prod_eq L x r] at hle
        change u y + M * α ≤ u x + r * α at hle
        simp only [hα0, mul_zero, add_zero] at hle
        exact hle
      have h1 : u (x + (δ / 2) • z) ≤ u x := hle_of_mem _ (hball hpos_mem)
      have h2 : u (x + (-(δ / 2)) • z) ≤ u x := hle_of_mem _ (hball hneg_mem)
      rw [map_add, map_smul, smul_eq_mul] at h1 h2
      have h1' : (δ / 2) * u z ≤ 0 := by linarith
      have h2' : 0 ≤ (δ / 2) * u z := by
        rw [neg_mul] at h2
        linarith
      have hzero : (δ / 2) * u z = 0 := le_antisymm h1' h2'
      exact (mul_eq_zero.mp hzero).resolve_left (half_pos hδ).ne'
    refine ContinuousLinearMap.ext fun ⟨y, t⟩ ↦ ?_
    rw [zero_apply, apply_prod_eq L y t]
    change u y + t * α = 0
    rw [hu_zero y, hα0, mul_zero, add_zero]
  refine ⟨(-α)⁻¹ • u, fun y ↦ ?_⟩
  cases hfy : f y with
  | bot => exact absurd hfy (hbot y)
  | top => exact le_top
  | coe t =>
    have hyt_mem : (y, t) ∈ realEpigraph f := by
      rw [mem_realEpigraph_iff]
      exact hfy.le
    have hle : L (y, t) ≤ L (x, r) := hLmax (y, t) hyt_mem
    rw [apply_prod_eq L y t, apply_prod_eq L x r] at hle
    change u y + t * α ≤ u x + r * α at hle
    rw [← hfx, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [smul_apply, smul_eq_mul, map_sub]
    have hinv : (-α)⁻¹ * (u y - u x) ≤ t - r := by
      rw [inv_mul_le_iff₀ (neg_pos.mpr hα_neg), mul_comm (-α), sub_mul, mul_neg, mul_neg]
      linarith
    linarith

/-- If `realEpigraph f` is convex, `f` never attains `⊥`, `f x < ⊤`, and `f` is continuous at `x`,
then `fenchelSubdiff f x` is nonempty. -/
theorem exists_mem_fenchelSubdiff_of_continuousAt
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f : E → EReal} (hconv : Convex ℝ (realEpigraph f)) (hbot : ∀ y : E, f y ≠ ⊥)
    {x : E} (hx : f x < ⊤) (hcont : ContinuousAt f x) :
    (fenchelSubdiff f x).Nonempty := by
  refine exists_mem_fenchelSubdiff_of_eventually_le hconv hbot ?_
  have hlt : f x < (((f x).toReal + 1 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hx.ne (hbot x), EReal.coe_lt_coe_iff]
    exact lt_add_one _
  exact ⟨(f x).toReal + 1,
    Filter.Eventually.mono (hcont.preimage_mem_nhds (Iio_mem_nhds hlt)) fun _ hy ↦ le_of_lt hy⟩

/-- The `interior (dom f)` case of **Rockafellar Theorem 23.4**: on a finite-dimensional real
normed space `E`, if `realEpigraph f` is convex and `f` never attains `⊥`, then `fenchelSubdiff f x`
is nonempty at every interior point `x ∈ interior {y | f y < ⊤}` of the effective domain. -/
theorem exists_mem_fenchelSubdiff_of_mem_interior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} (hconv : Convex ℝ (realEpigraph f)) (hbot : ∀ y : E, f y ≠ ⊥)
    {x : E} (hx : x ∈ interior {y : E | f y < ⊤}) :
    (fenchelSubdiff f x).Nonempty := by
  have hconv_on : ConvexOn ℝ {y : E | f y < ⊤} (fun y ↦ (f y).toReal) :=
    convexOn_toReal_of_convex_realEpigraph hconv hbot
  have hcont_at : ContinuousAt (fun y ↦ (f y).toReal) x :=
    hconv_on.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  have hU1 : (fun y ↦ (f y).toReal) ⁻¹' Set.Iio ((f x).toReal + 1) ∈ 𝓝 x :=
    hcont_at.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
  have hU2 : interior {y : E | f y < ⊤} ∈ 𝓝 x := isOpen_interior.mem_nhds hx
  refine exists_mem_fenchelSubdiff_of_eventually_le hconv hbot
    ⟨(f x).toReal + 1, Filter.Eventually.mono (Filter.inter_mem hU2 hU1) fun y hy ↦ ?_⟩
  have hy_top : f y < ⊤ := interior_subset hy.1
  rw [← EReal.coe_toReal hy_top.ne (hbot y)]
  exact EReal.coe_le_coe (le_of_lt hy.2)

end FenchelSubdiff

section RealSpecialization

/-- On `ℝ`, evaluating `fenchelConjugate f` at the linear functional `y ↦ θ * y` gives
`⨆ y : ℝ, ((θ * y : ℝ) : EReal) - f y`. -/
lemma fenchelConjugate_toSpanSingleton (f : ℝ → EReal) (θ : ℝ) :
    fenchelConjugate f (ContinuousLinearMap.toSpanSingleton ℝ θ) =
      ⨆ y : ℝ, ((θ * y : ℝ) : EReal) - f y := by
  unfold fenchelConjugate
  refine iSup_congr fun y ↦ ?_
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

/-- One-dimensional **Fenchel–Moreau theorem** on `ℝ`: for any lower semicontinuous function
`f : ℝ → EReal` with convex real epigraph that never attains `⊥`,
`⨆ θ : ℝ, ((θ * x : ℝ) : EReal) - (⨆ y : ℝ, ((θ * y : ℝ) : EReal) - f y) = f x`. -/
theorem fenchelMoreau_real {f : ℝ → EReal}
    (hconv : Convex ℝ (realEpigraph f)) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ y : ℝ, f y ≠ ⊥) (x : ℝ) :
    (⨆ θ : ℝ, ((θ * x : ℝ) : EReal) - (⨆ y : ℝ, ((θ * y : ℝ) : EReal) - f y)) = f x := by
  rw [← fenchelBiconjugate_eq hconv hlsc hbot x]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun θ ↦ ?_
    have hθ : ContinuousLinearMap.toSpanSingleton ℝ θ x = θ * x := by
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    rw [← hθ, ← fenchelConjugate_toSpanSingleton f θ]
    exact le_iSup (fun l : ℝ →L[ℝ] ℝ ↦ (l x : EReal) - fenchelConjugate f l)
      (ContinuousLinearMap.toSpanSingleton ℝ θ)
  · refine iSup_le fun l ↦ ?_
    have hconj : fenchelConjugate f l = ⨆ y : ℝ, ((l 1 * y : ℝ) : EReal) - f y := by
      calc fenchelConjugate f l
          = fenchelConjugate f (ContinuousLinearMap.toSpanSingleton ℝ (l 1)) := by
            rw [ContinuousLinearMap.toSpanSingleton_apply_map_one]
        _ = ⨆ y : ℝ, ((l 1 * y : ℝ) : EReal) - f y :=
            fenchelConjugate_toSpanSingleton f (l 1)
    have hlx : l x = l 1 * x := by
      calc l x
          = ContinuousLinearMap.toSpanSingleton ℝ (l 1) x := by
            rw [ContinuousLinearMap.toSpanSingleton_apply_map_one]
        _ = l 1 * x := by
            rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    rw [hlx, hconj]
    exact le_iSup
      (fun θ : ℝ ↦ ((θ * x : ℝ) : EReal) - (⨆ y : ℝ, ((θ * y : ℝ) : EReal) - f y)) (l 1)

end RealSpecialization
