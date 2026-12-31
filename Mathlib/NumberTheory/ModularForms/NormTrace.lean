/-
Copyright (c) 2025 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-!
# Restriction, translation, norm and trace

This file defines operations on modular forms, cusp forms, and slash-invariant forms which change
the level:

* restriction maps (making the level group smaller, without changing the underlying function)
* translation maps (acting by a slash operator on the underlying function, and conjugating the
  level group)
* trace and norm maps (making the level group larger, by taking a sum / product of translates by
  coset representatives).

As an application, we show that a modular form of weight `≤ 0` (and any level) must be
constant, using norm maps to reduce to the case of level `SL(2, ℤ)`.
-/

@[expose] public section

open UpperHalfPlane OnePoint

open scoped ModularForm

variable {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ]
  {k : ℤ} {f : F} {g : GL (Fin 2) ℝ}

section Translate

open ConjAct
open scoped Pointwise

variable (f g) in
/-- Translating a `SlashInvariantForm` by `g : GL (Fin 2) ℝ`, to obtain a new
`SlashInvariantForm` of level `g⁻¹ 𝒢 g`. -/
@[simps -fullyApplied]
noncomputable def SlashInvariantForm.translate [SlashInvariantFormClass F 𝒢 k] :
    SlashInvariantForm (toConjAct g⁻¹ • 𝒢) k where
  toFun := f ∣[k] g
  slash_action_eq' j hj := by
    rw [map_inv, 𝒢.mem_inv_pointwise_smul_iff, toConjAct_smul] at hj
    simpa [← SlashAction.slash_mul] using congr_arg (· ∣[k] g) (slash_action_eqn f _ hj)

variable (f g) in
/-- Translating a `ModularForm` by `GL(2, ℝ)`, to obtain a new `ModularForm`. -/
@[simps! -fullyApplied]
noncomputable def ModularForm.translate [ModularFormClass F 𝒢 k] :
    ModularForm (toConjAct g⁻¹ • 𝒢) k where
  __ := SlashInvariantForm.translate f g
  bdd_at_cusps' {c} hc γ hγ := by
    rw [SlashInvariantForm.toFun_eq_coe, SlashInvariantForm.coe_translate,
      ← SlashAction.slash_mul, ← isBoundedAt_infty_iff, ← OnePoint.IsBoundedAt.smul_iff]
    apply ModularFormClass.bdd_at_cusps f
    simpa [mul_smul, hγ] using hc.smul g
  holo' := (ModularFormClass.holo f).slash k g

variable (f g) in
/-- Translating a `CuspForm` by `SL(2, ℤ)`, to obtain a new `CuspForm`. -/
@[simps! -fullyApplied]
noncomputable def CuspForm.translate [CuspFormClass F 𝒢 k] :
    CuspForm (toConjAct g⁻¹ • 𝒢) k where
  __ := ModularForm.translate f g
  zero_at_cusps' {c} hc γ hγ := by
    rw [SlashInvariantForm.toFun_eq_coe, ModularForm.toSlashInvariantForm_coe,
      ModularForm.coe_translate, ← SlashAction.slash_mul, ← isZeroAt_infty_iff,
      ← OnePoint.IsZeroAt.smul_iff]
    apply CuspFormClass.zero_at_cusps f
    simpa [mul_smul, hγ] using hc.smul g

end Translate

section Restrict

namespace SlashInvariantForm

/-- Regard a modular form as a form for a subgroup of its level. -/
@[simps -fullyApplied]
def restrict (hGH : 𝒢 ≤ ℋ) (f : SlashInvariantForm ℋ k) : SlashInvariantForm 𝒢 k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (hGH hg)

lemma restrict_injective (hGH : 𝒢 ≤ ℋ) : Function.Injective (restrict (k := k) hGH) :=
  fun _ _ hfg ↦ ext fun τ ↦ congr($hfg τ)

@[simp] lemma restrict_eq_zero_iff (hGH : 𝒢 ≤ ℋ) {f : SlashInvariantForm ℋ k} :
    restrict hGH f = 0 ↔ f = 0 :=
  (restrict_injective hGH).eq_iff' rfl

@[simp] lemma restrict_translate (hGH : 𝒢 ≤ ℋ) {f : SlashInvariantForm ℋ k} (g) :
    restrict (by simpa using hGH) (translate f g) = translate (restrict hGH f) g :=
  (rfl)

end SlashInvariantForm

namespace ModularForm

/-- Regard a modular form as a form for a subgroup of its level. -/
@[simps -fullyApplied] def restrict (hGH : 𝒢 ≤ ℋ) (f : ModularForm ℋ k) : ModularForm 𝒢 k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (hGH hg)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono hGH)

lemma restrict_injective (hGH : 𝒢 ≤ ℋ) : Function.Injective (restrict (k := k) hGH) :=
  fun _ _ hfg ↦ ext fun τ ↦ congr($hfg τ)

@[simp] lemma restrict_eq_zero_iff (hGH : 𝒢 ≤ ℋ) {f : ModularForm ℋ k} :
    restrict hGH f = 0 ↔ f = 0 :=
  (restrict_injective hGH).eq_iff' rfl

@[simp] lemma restrict_translate (hGH : 𝒢 ≤ ℋ) {f : ModularForm ℋ k} (g) :
    restrict (by simpa using hGH) (translate f g) = translate (restrict hGH f) g :=
  rfl

section restrictₗ -- do we want this for CuspForm etc? probably not so useful?

variable (k) (R : Type*) [Semiring R] [SMul R ℂ]
  [Module R (ModularForm 𝒢 k)] [Module R (ModularForm ℋ k)]
  [IsSMulApply R (ModularForm 𝒢 k)] [IsSMulApply R (ModularForm ℋ k)]

/-- Restriction bundled as a linear map. The typeclass assumptions will be satisfied for `R = ℝ`
and any levels, or `R = ℂ` if `HasDetOne` is available. -/
@[simps -fullyApplied]
def restrictₗ (hGH : 𝒢 ≤ ℋ) : ModularForm ℋ k →ₗ[R] ModularForm 𝒢 k where
  toFun := restrict hGH
  map_add' _ _ := rfl
  map_smul' _ _ := by ext; simp

lemma restrictₗ_injective (hGH : 𝒢 ≤ ℋ) : Function.Injective (restrictₗ k R hGH) :=
  restrict_injective hGH

end restrictₗ

end ModularForm

namespace CuspForm

/-- Regard a cusp form as a form for a subgroup of its level. -/
@[simps -fullyApplied]
def restrict (hGH : 𝒢 ≤ ℋ) (f : CuspForm ℋ k) : CuspForm 𝒢 k where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (hGH hg)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono hGH)

lemma restrict_injective (hGH : 𝒢 ≤ ℋ) : Function.Injective (restrict (k := k) hGH) :=
  fun _ _ hfg ↦ ext fun τ ↦ congr($hfg τ)

@[simp] lemma restrict_eq_zero_iff (hGH : 𝒢 ≤ ℋ) {f : CuspForm ℋ k} :
    restrict hGH f = 0 ↔ f = 0 :=
  (restrict_injective hGH).eq_iff' rfl

@[simp] lemma restrict_translate (hGH : 𝒢 ≤ ℋ) {f : CuspForm ℋ k} (g) :
    restrict (by simpa using hGH) (translate f g) = translate (restrict hGH f) g :=
  rfl

end CuspForm

end Restrict

local notation "𝒬" => ℋ ⧸ (𝒢.subgroupOf ℋ)

instance : MulAction ℋ ℋ := Monoid.toMulAction ..
instance : MulAction ℋ 𝒬 := .quotient ..

namespace SlashInvariantForm

variable [SlashInvariantFormClass F 𝒢 k] (f : F)

/-- For `f` invariant under `𝒢`, this is a function on `(ℋ ⧸ 𝒢 ⊓ ℋ) × ℍ → ℂ` which packages up the
translates of `f` by `ℋ`. -/
noncomputable def quotientFunc (q : 𝒬) (τ : ℍ) : ℂ :=
  q.liftOn (fun g ↦ ((f : ℍ → ℂ) ∣[k] g.val⁻¹) τ) (fun h h' hhh' ↦ by
    obtain ⟨j, hj, hj'⟩ : ∃ g ∈ 𝒢, h' = h * g := by
      rw [← Quotient.eq_iff_equiv, Quotient.eq, QuotientGroup.leftRel_apply] at hhh'
      exact ⟨h⁻¹ * h', hhh', mod_cast (mul_inv_cancel_left h h').symm⟩
    simp [hj', SlashAction.slash_mul, SlashInvariantFormClass.slash_action_eq f j⁻¹ (inv_mem hj)])

@[simp] lemma quotientFunc_mk (h : ℋ) : quotientFunc f ⟦h⟧ = (f : ℍ → ℂ) ∣[k] h.val⁻¹ :=
  rfl

lemma quotientFunc_smul {h} (hh : h ∈ ℋ) (q : 𝒬) :
    quotientFunc f q ∣[k] h = quotientFunc f ((⟨h, hh⟩ : ℋ)⁻¹ • q) := by
  induction q using Quotient.inductionOn with
  | h r => simp [SlashAction.slash_mul]

variable (ℋ) [𝒢.IsFiniteRelIndex ℋ]

/-- The trace of a slash-invariant form, as a slash-invariant form. -/
@[simps! -fullyApplied]
protected noncomputable def trace : SlashInvariantForm ℋ k where
  toFun := let := Fintype.ofFinite 𝒬; ∑ q : 𝒬, quotientFunc f q
  slash_action_eq' h hh := by
    let := Fintype.ofFinite 𝒬
    simpa [SlashAction.sum_slash, quotientFunc_smul f hh]
      using Equiv.sum_comp (MulAction.toPerm (_ : ℋ)) _

/-- The norm of a slash-invariant form, as a slash-invariant form. -/
@[simps! -fullyApplied]
protected noncomputable def norm [ℋ.HasDetPlusMinusOne] :
    SlashInvariantForm ℋ (k * Nat.card 𝒬) where
  toFun := let := Fintype.ofFinite 𝒬; ∏ q : 𝒬, quotientFunc f q
  slash_action_eq' h hh := by
    let := Fintype.ofFinite 𝒬
    simpa [← Finset.card_univ, ModularForm.prod_slash, Nat.card_eq_fintype_card,
      quotientFunc_smul f hh, Subgroup.HasDetPlusMinusOne.abs_det hh,
      -Matrix.GeneralLinearGroup.val_det_apply] using Equiv.prod_comp (MulAction.toPerm (_ : ℋ)) _

end SlashInvariantForm

open SlashInvariantForm

section ModularForm

variable (ℋ) (f) [𝒢.IsFiniteRelIndex ℋ]

/-- The trace of a modular form, as a modular form. -/
@[simps! -fullyApplied]
protected noncomputable def ModularForm.trace [ModularFormClass F 𝒢 k] : ModularForm ℋ k where
  __ := SlashInvariantForm.trace ℋ f
  holo' := .sum (Quotient.forall.mpr fun ⟨r, hr⟩ _ ↦ (translate f r⁻¹).holo')
  bdd_at_cusps' h γ := by
    rintro rfl
    rw [SlashInvariantForm.trace, IsBoundedAtImInfty, Filter.BoundedAtFilter,
      SlashAction.sum_slash, Finset.sum_fn]
    refine .fun_sum (Quotient.forall.mpr fun ⟨r, hr⟩ _ ↦ (translate f _).bdd_at_cusps' ?_ γ rfl)
    simpa using h.of_isFiniteRelIndex_conj hr

/-- The trace of a cusp form, as a cusp form. -/
@[simps! -fullyApplied]
protected noncomputable def CuspForm.trace [CuspFormClass F 𝒢 k] : CuspForm ℋ k where
  __ := ModularForm.trace ℋ f
  zero_at_cusps' h γ := by
    rintro rfl
    simp_rw [ModularForm.toFun_eq_coe, ModularForm.coe_trace, IsZeroAtImInfty, Filter.ZeroAtFilter,
      SlashAction.sum_slash, Finset.sum_fn]
    let := Fintype.ofFinite 𝒬
    rw [show (0 : ℂ) = ∑ c : ℋ ⧸ 𝒢.subgroupOf ℋ, 0 by simp]
    refine tendsto_finsetSum _ (Quotient.forall.mpr fun ⟨r, hr⟩ _ ↦ ?_)
    refine (translate f _).zero_at_cusps' ?_ γ rfl
    simpa using h.of_isFiniteRelIndex_conj hr

/-- The norm of a modular form, as a modular form. -/
@[simps! -fullyApplied]
protected noncomputable def ModularForm.norm [ℋ.HasDetPlusMinusOne] [ModularFormClass F 𝒢 k] :
    ModularForm ℋ (k * Nat.card 𝒬) where
  __ := SlashInvariantForm.norm ℋ f
  holo' := .prod (Quotient.forall.mpr fun ⟨r, hr⟩ _ ↦ (translate f r⁻¹).holo')
  bdd_at_cusps' h γ := by
    rintro rfl
    simp_rw [SlashInvariantForm.norm, IsBoundedAtImInfty, Filter.BoundedAtFilter]
    let := Fintype.ofFinite 𝒬
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ModularForm.prod_slash]
    apply Asymptotics.IsBigO.const_smul_left
    rw [show (1 : ℍ → ℝ) = (fun x ↦ ∏ (i : 𝒬), 1) by ext; simp, Finset.prod_fn]
    refine .finsetProd (Quotient.forall.mpr fun ⟨r, hr⟩ _ ↦ (translate f _).bdd_at_cusps' ?_ γ rfl)
    simpa using h.of_isFiniteRelIndex_conj hr

variable {f} in
lemma ModularForm.norm_ne_zero [ℋ.HasDetPlusMinusOne] [ModularFormClass F 𝒢 k]
    (hf : (f : ℍ → ℂ) ≠ 0) : ModularForm.norm ℋ f ≠ 0 := by
  contrapose hf
  rw [← DFunLike.coe_injective.eq_iff, coe_norm, FunLike.coe_zero, prod_eq_zero_iff] at hf
  · simpa [QuotientGroup.exists_mk] using hf
  · exact Quotient.forall.mpr fun r _ ↦ (translate f r.val⁻¹).holo'

lemma ModularForm.norm_eq_zero_iff [ℋ.HasDetPlusMinusOne] [ModularFormClass F 𝒢 k] :
    ModularForm.norm ℋ f = 0 ↔ (f : ℍ → ℂ) = 0 := by
  refine ⟨fun hn ↦ ?_, fun hf ↦ ?_⟩
  · contrapose! hn
    exact norm_ne_zero ℋ hn
  · ext τ
    simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa using congr($hf τ)⟩

section norm_trace_restrict

variable {ℋ} (f : ModularForm ℋ k)

omit [Subgroup.IsFiniteRelIndex 𝒢 ℋ] in
lemma quotientFunc_restrict (hGH : 𝒢 ≤ ℋ) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    quotientFunc (f.restrict hGH) q = f := by
  induction q using QuotientGroup.induction_on' with
  | H g => simp [slash_action_eqn _ _ (inv_mem g.property)]

/-- Composite of trace and restriction maps. -/
lemma trace_restrict (hGH : 𝒢 ≤ ℋ) :
    .trace ℋ (f.restrict hGH) = 𝒢.relIndex ℋ • f := by
  let : Fintype 𝒬 := Fintype.ofFinite _
  ext
  rw [ModularForm.coe_trace, Finset.sum_apply]
  simp [quotientFunc_restrict, Subgroup.index_eq_card, Subgroup.relIndex, Nat.card_eq_fintype_card]

/-- Composite of norm and restriction maps. Formulated as an equality after coercing to functions,
to avoid issues with type equality. -/
lemma norm_restrict (hGH : 𝒢 ≤ ℋ) [ℋ.HasDetPlusMinusOne] :
    ModularForm.norm ℋ (f.restrict hGH) = (f : ℍ → ℂ) ^ 𝒢.relIndex ℋ := by
  let : Fintype 𝒬 := Fintype.ofFinite _
  ext
  rw [ModularForm.coe_norm, Finset.prod_apply]
  simp [quotientFunc_restrict, Subgroup.index_eq_card, Subgroup.relIndex, Nat.card_eq_fintype_card]

end norm_trace_restrict

open scoped MatrixGroups

lemma ModularForm.isZero_of_neg_weight [𝒢.IsArithmetic]
    {k : ℤ} (hk : k < 0) (f : ModularForm 𝒢 k) : f = 0 := by
  suffices ModularForm.norm 𝒮ℒ f = 0 by simpa [ModularForm.norm_eq_zero_iff]
  ext
  rw [ModularFormClass.levelOne_neg_weight_eq_zero
    (mul_neg_of_neg_of_pos hk <| mod_cast Nat.pos_of_ne_zero 𝒢.relIndex_ne_zero)
    (ModularForm.norm 𝒮ℒ f), Pi.zero_apply, zero_apply]

private lemma ModularForm.eq_const_of_weight_zero₀ [𝒢.IsArithmetic] [𝒢.HasDetOne]
    (f : ModularForm 𝒢 0) : ∃ c, (f : ℍ → ℂ) = Function.const ℍ c := by
  -- Consider the norm of `f - (f I)`. This must be a constant, since it's a weight 0 level 1 form.
  let : ModularFormClass (ModularForm 𝒮ℒ (0 * Nat.card (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ))) 𝒮ℒ 0 := by
    rw [zero_mul]; infer_instance
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
    (ModularForm.norm 𝒮ℒ (f - .const (f .I)))
  -- But the constant must be 0, since `f - f I` vanishes at `I`.
  have : ModularForm.norm 𝒮ℒ (f - .const (f .I)) .I = 0 := by
    simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simp⟩
  obtain rfl : c = 0 := by simpa [hc]
  -- So `f - f I` has zero norm, hence it's the zero form.
  simp only [Function.const_zero, FunLike.coe_zero_iff, norm_eq_zero_iff, sub_eq_zero] at hc
  exact ⟨f .I, by rw [hc, ModularForm.coe_const, Function.const_apply]⟩

lemma ModularForm.eq_const_of_weight_zero [𝒢.IsArithmetic] (f : ModularForm 𝒢 0) :
    ∃ c, (f : ℍ → ℂ) = Function.const ℍ c :=
  eq_const_of_weight_zero₀ (𝒢 := 𝒢 ⊓ 𝒮ℒ) {
    toFun := f
    holo' := f.holo'
    bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono inf_le_left)
    slash_action_eq' γ hγ := f.slash_action_eq' γ hγ.1 }

end ModularForm

end
