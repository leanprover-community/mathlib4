/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fenchel–Moreau duality

This file develops Fenchel conjugate duality and proves the Fenchel–Moreau biconjugation theorem
for extended-real-valued functions `f : E → EReal` on real topological vector spaces.

## Main definitions

* `realEpigraph f`: The real epigraph `{(x, t) : E × ℝ | f x ≤ (t : EReal)}` of `f : E → EReal`.
* `fenchelConjugate f l`: The Fenchel conjugate `f*(l) = ⨆ x : E, (l x : EReal) - f x` for a
  continuous linear functional `l : E →L[ℝ] ℝ`.
* `fenchelBiconjugate f x`: The Fenchel biconjugate
  `f**(x) = ⨆ l : E →L[ℝ] ℝ, (l x : EReal) - fenchelConjugate f l`.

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
* `fenchelMoreau_real`: One-dimensional Fenchel–Moreau duality on `ℝ`.

## References

* {cite "rockafellar1970"}[R. T. Rockafellar, _Convex Analysis_], Corollary 12.2.1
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
  have hL (y : E) (t : ℝ) : L (y, t) = u y + t * α := by
    rw [← L.comp_inl_add_comp_inr (y, t)]
    simpa [u, α, smul_eq_mul] using congrArg (u y + ·) ((L.comp (.inr ℝ E ℝ)).map_smul t 1)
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
    rw [hL x a, hL y t] at hlt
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
  have hL (t : ℝ) : L (x, t) = L.comp (.inl ℝ E ℝ) x + t * L (0, 1) := by
    rw [← L.comp_inl_add_comp_inr (x, t)]
    simpa [smul_eq_mul] using
      congrArg (L.comp (.inl ℝ E ℝ) x + ·) ((L.comp (.inr ℝ E ℝ)).map_smul t 1)
  rw [hL a, hL r] at hlt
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
    have hL (y : E) (t : ℝ) : L (y, t) = u y + t * α := by
      rw [← L.comp_inl_add_comp_inr (y, t)]
      simpa [u, α, smul_eq_mul] using congrArg (u y + ·) ((L.comp (.inr ℝ E ℝ)).map_smul t 1)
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
      rw [hL x₀ (r₀ + t)] at hgt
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
        rw [hL x a, hα0, mul_zero, add_zero] at h
        exact h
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
            rw [hL y r, hα0, mul_zero, add_zero] at h
            exact h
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
