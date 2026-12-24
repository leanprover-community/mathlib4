/-
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Jireh Loreaux
-/
module

public import Mathlib.Analysis.Normed.Lp.LittleLp.Basic

set_option doc.verso.suggestions false

/-!
# Single-coordinate elements of ℓp space

We define `lp.single p i a`, the element of `lp E p` which is `a` at coordinate `i` and zero
elsewhere, and show that for `p ≠ ∞` every element of `lp E p` is the sum of its coordinates.

## Main results

* `lp.hasSum_single`: for `p ≠ ∞`, `f : lp E p` is the sum of `lp.single p i (f i)` over `i`.
* `lp.ext_continuousLinearMap`: for `p ≠ ∞`, continuous linear maps out of `lp E p` agree if they
  agree on `lp.single`.
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Function

variable {𝕜 : Type*} {α : Type*} {E : α → Type*} {p : ℝ≥0∞} [∀ i, NormedAddCommGroup (E i)]

namespace lp

section Single

variable [NormedRing 𝕜] [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]
variable [DecidableEq α]

/-- The element of `lp E p` which is `a : E i` at the index `i`, and zero elsewhere. -/
protected def single (p) (i : α) (a : E i) : lp E p :=
  ⟨Pi.single i a, by
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    refine (Set.finite_singleton i).subset ?_
    intro j
    simp only [Set.mem_singleton_iff, Ne,
      Set.mem_ofPred_eq]
    rw [not_imp_comm]
    intro h
    exact Pi.single_eq_of_ne h _⟩

@[norm_cast]
protected theorem coeFn_single (p) (i : α) (a : E i) :
    ⇑(lp.single p i a) = Pi.single i a := rfl

@[simp]
protected theorem single_apply (p) (i : α) (a : E i) (j : α) :
    lp.single p i a j = Pi.single i a j :=
  rfl

protected theorem single_apply_self (p) (i : α) (a : E i) : lp.single p i a i = a :=
  Pi.single_eq_same _ _

protected theorem single_apply_ne (p) (i : α) (a : E i) {j : α} (hij : j ≠ i) :
    lp.single p i a j = 0 :=
  Pi.single_eq_of_ne hij _

@[simp]
protected theorem single_zero (p) (i : α) :
    lp.single p i (0 : E i) = 0 :=
  ext <| Pi.single_zero _

@[simp]
protected theorem single_add (p) (i : α) (a b : E i) :
    lp.single p i (a + b) = lp.single p i a + lp.single p i b :=
  ext <| Pi.single_add _ _ _

/-- `single` as an `AddMonoidHom`. -/
@[simps]
def singleAddMonoidHom (p) (i : α) : E i →+ lp E p where
  toFun := lp.single p i
  map_zero' := lp.single_zero _ _
  map_add' := lp.single_add _ _

@[simp]
protected theorem single_neg (p) (i : α) (a : E i) : lp.single p i (-a) = -lp.single p i a :=
  ext <| Pi.single_neg _ _

@[simp]
protected theorem single_sub (p) (i : α) (a b : E i) :
    lp.single p i (a - b) = lp.single p i a - lp.single p i b :=
  ext <| Pi.single_sub _ _ _

@[simp]
protected theorem single_smul (p) (i : α) (c : 𝕜) (a : E i) :
    lp.single p i (c • a) = c • lp.single p i a :=
  ext <| Pi.single_smul _ _ _

/-- `single` as a `LinearMap`. -/
@[simps]
def lsingle (p) (i : α) : E i →ₗ[𝕜] lp E p where
  toFun := lp.single p i
  __ := singleAddMonoidHom p i
  map_smul' := lp.single_smul p i

/-- The basis for `ℓ⁰(α, 𝕜)` given by `lp.single`. -/
@[simps repr_apply]
noncomputable def zeroBasis : Module.Basis α 𝕜 ℓ⁰(α, 𝕜) where
  repr :=
    { toFun x := .ofSupportFinite ⇑x <| memℓp_zero_iff.mp x.memℓp
      invFun x := ⟨⇑x, memℓp_zero_iff.mpr x.hasFiniteSupport⟩
      map_add' _ _ := Finsupp.ext fun _ ↦ rfl
      map_smul' _ _ := Finsupp.ext fun _ ↦ rfl
      left_inv _ := rfl
      right_inv _ := Finsupp.ext fun _ ↦ rfl }

set_option backward.isDefEq.respectTransparency false in
lemma zeroBasis_apply (i : α) : zeroBasis i = lp.single 0 i (1 : 𝕜) := by
  ext; simp [zeroBasis, Finsupp.single_apply, Pi.single, Function.update, eq_comm]

protected theorem norm_sum_single (hp : 0 < p.toReal) (f : Π i, E i) (s : Finset α) :
    ‖∑ i ∈ s, lp.single p i (f i)‖ ^ p.toReal = ∑ i ∈ s, ‖f i‖ ^ p.toReal := by
  refine (hasSum_norm hp (∑ i ∈ s, lp.single p i (f i))).unique ?_
  simp only [lp.coeFn_single, FunLike.coe_sum, Finset.sum_apply, Finset.sum_pi_single]
  have h : ∀ i ∉ s, ‖ite (i ∈ s) (f i) 0‖ ^ p.toReal = 0 := fun i hi ↦ by
    simp [ite_eq_right hi, Real.zero_rpow hp.ne']
  have h' : ∀ i ∈ s, ‖f i‖ ^ p.toReal = ‖ite (i ∈ s) (f i) 0‖ ^ p.toReal := by
    intro i hi
    rw [ite_eq_left hi]
  simpa [Finset.sum_congr rfl h'] using hasSum_sum_of_ne_finset_zero h

@[simp]
protected theorem norm_single (hp : 0 < p) (i : α) (x : E i) : ‖lp.single p i x‖ = ‖x‖ := by
  have : Nonempty α := ⟨i⟩
  induction p with
  | top =>
    simp only [norm_eq_ciSup, lp.coeFn_single]
    refine
      ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun j => ?_) fun n hn => ⟨i, hn.trans_eq ?_⟩
    · obtain rfl | hij := Decidable.eq_or_ne i j
      · rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne' hij, _root_.norm_zero]
        exact norm_nonneg _
    · rw [Pi.single_eq_same]
  | coe p =>
    have : 0 < (p : ℝ≥0∞).toReal := by simpa using hp
    rw [norm_eq_tsum_rpow this, tsum_eq_single i, lp.coeFn_single, one_div,
      Real.rpow_rpow_inv _ this.ne', Pi.single_eq_same]
    · exact norm_nonneg _
    · intro j hji
      rw [lp.coeFn_single, Pi.single_eq_of_ne hji, _root_.norm_zero, Real.zero_rpow this.ne']

theorem isometry_single [Fact (1 ≤ p)] (i : α) : Isometry (lp.single (E := E) p i) :=
  AddMonoidHomClass.isometry_of_norm (lp.singleAddMonoidHom (E := E) p i) fun _ ↦
    lp.norm_single (zero_lt_one.trans_le Fact.out) _ _

variable (p E) in
/-- `lp.single` as a continuous morphism of additive monoids. -/
def singleContinuousAddMonoidHom [Fact (1 ≤ p)] (i : α) :
    ContinuousAddMonoidHom (E i) (lp E p) where
  __ := singleAddMonoidHom p i
  continuous_toFun := isometry_single i |>.continuous

@[simp]
theorem singleContinuousAddMonoidHom_apply [Fact (1 ≤ p)] (i : α) (x : E i) :
    singleContinuousAddMonoidHom E p i x = lp.single p i x :=
  rfl

variable (𝕜 p E) in
/-- `lp.single` as a continuous linear map. -/
def singleContinuousLinearMap [Fact (1 ≤ p)] (i : α) : E i →L[𝕜] lp E p where
  __ := lsingle p i
  cont := isometry_single i |>.continuous

@[simp]
theorem singleContinuousLinearMap_apply [Fact (1 ≤ p)] (i : α) (x : E i) :
    singleContinuousLinearMap 𝕜 E p i x = lp.single p i x :=
  rfl

protected theorem norm_sub_norm_compl_sub_single (hp : 0 < p.toReal) (f : lp E p) (s : Finset α) :
    ‖f‖ ^ p.toReal - ‖f - ∑ i ∈ s, lp.single p i (f i)‖ ^ p.toReal =
      ∑ i ∈ s, ‖f i‖ ^ p.toReal := by
  refine ((hasSum_norm hp f).sub (hasSum_norm hp (f - ∑ i ∈ s, lp.single p i (f i)))).unique ?_
  let F : α → ℝ := fun i => ‖f i‖ ^ p.toReal - ‖(f - ∑ i ∈ s, lp.single p i (f i)) i‖ ^ p.toReal
  have hF : ∀ i ∉ s, F i = 0 := by
    intro i hi
    suffices ‖f i‖ ^ p.toReal - ‖f i - ite (i ∈ s) (f i) 0‖ ^ p.toReal = 0 by
      simpa only [FunLike.coe_sub, FunLike.coe_sum, lp.coeFn_single, Pi.sub_apply, Finset.sum_apply,
        Finset.sum_pi_single, F] using this
    simp only [ite_eq_right hi, sub_zero, sub_self]
  have hF' : ∀ i ∈ s, F i = ‖f i‖ ^ p.toReal := by
    intro i hi
    simp only [F, FunLike.coe_sum, lp.single_apply, ite_eq_left hi, sub_self, FunLike.coe_sub,
      Pi.sub_apply, Finset.sum_apply, Finset.sum_pi_single, sub_eq_self]
    simp [Real.zero_rpow hp.ne']
  have : HasSum F (∑ i ∈ s, F i) := hasSum_sum_of_ne_finset_zero hF
  rwa [Finset.sum_congr rfl hF'] at this

protected theorem norm_compl_sum_single (hp : 0 < p.toReal) (f : lp E p) (s : Finset α) :
    ‖f - ∑ i ∈ s, lp.single p i (f i)‖ ^ p.toReal = ‖f‖ ^ p.toReal - ∑ i ∈ s, ‖f i‖ ^ p.toReal := by
  linarith [lp.norm_sub_norm_compl_sub_single hp f s]

/-- The canonical finitely-supported approximations to an element `f` of `lp` converge to it, in the
`lp` topology. -/
protected theorem hasSum_single [Fact (1 ≤ p)] (hp : p ≠ ⊤) (f : lp E p) :
    HasSum (fun i : α => lp.single p i (f i : E i)) f := by
  have hp₀ : 0 < p := zero_lt_one.trans_le Fact.out
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀.ne' hp
  have := lp.hasSum_norm hp' f
  rw [HasSum, Metric.tendsto_nhds] at this ⊢
  intro ε hε
  refine (this _ (Real.rpow_pos_of_pos hε p.toReal)).mono ?_
  intro s hs
  rw [← Real.rpow_lt_rpow_iff dist_nonneg (le_of_lt hε) hp']
  rw [dist_comm] at hs
  simp only [dist_eq_norm, Real.norm_eq_abs] at hs ⊢
  have H : ‖(∑ i ∈ s, lp.single p i (f i : E i)) - f‖ ^ p.toReal =
      ‖f‖ ^ p.toReal - ∑ i ∈ s, ‖f i‖ ^ p.toReal := by
    simpa only [FunLike.coe_neg, Pi.neg_apply, lp.single_neg, Finset.sum_neg_distrib, neg_sub_neg,
      norm_neg, _root_.norm_neg] using lp.norm_compl_sum_single hp' (-f) s
  rw [← H] at hs
  have : |‖(∑ i ∈ s, lp.single p i (f i : E i)) - f‖ ^ p.toReal| =
      ‖(∑ i ∈ s, lp.single p i (f i : E i)) - f‖ ^ p.toReal := by
    simp only [Real.abs_rpow_of_nonneg (norm_nonneg _), abs_norm]
  exact this ▸ hs

/-- Two continuous additive maps from `lp E p` agree if they agree on `lp.single`.

See {library_note}`partially-applied ext lemmas`. -/
@[local ext] -- not globally `ext` due to `hp`
theorem ext_continuousAddMonoidHom
    {F : Type*} [AddCommMonoid F] [TopologicalSpace F] [T2Space F]
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) ⦃f g : ContinuousAddMonoidHom (lp E p) F⦄
    (h : ∀ i,
      f.comp (singleContinuousAddMonoidHom E p i) = g.comp (singleContinuousAddMonoidHom E p i)) :
    f = g := by
  ext x
  have := lp.hasSum_single hp x
  rw [← (this.map f f.continuous).tsum_eq, ← (this.map g g.continuous).tsum_eq]
  congr! 2 with i
  congrm $(h i) (x i)

/-- Two continuous linear maps from `lp E p` agree if they agree on `lp.single`.

See {library_note}`partially-applied ext lemmas`. -/
@[local ext] -- not globally `ext` due to `hp`
theorem ext_continuousLinearMap
    {F : Type*} [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [T2Space F]
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) ⦃f g : lp E p →L[𝕜] F⦄
    (h : ∀ i,
      f.comp (singleContinuousLinearMap 𝕜 E p i) = g.comp (singleContinuousLinearMap 𝕜 E p i)) :
    f = g :=
  ContinuousLinearMap.toContinuousAddMonoidHom_injective <|
    ext_continuousAddMonoidHom hp fun i => ContinuousLinearMap.toContinuousAddMonoidHom_inj.2 (h i)

end Single

end lp
