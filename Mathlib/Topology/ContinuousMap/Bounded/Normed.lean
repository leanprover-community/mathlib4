/-
Copyright (c) 2018 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Mario Carneiro, Yury Kudryashov, Heather Macbeth
-/
module

public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Inheritance of normed algebraic structures by bounded continuous functions

For various types of normed algebraic structures `β`, we show in this file that the space of
bounded continuous functions from `X` to `β` inherits the same normed structure, by using
pointwise operations and checking that they are compatible with the uniform distance.
-/

@[expose] public section

assert_not_exists CStarRing

open NNReal Set Function

universe u v w

variable {X : Type u} {β : Type v} {γ : Type w}

namespace BoundedContinuousFunction

section NormedAddCommGroup

variable [TopologicalSpace X] [SeminormedAddCommGroup β]
variable (f g : X →ᵇ β) {x : X} {C : ℝ}

noncomputable instance instNorm : Norm (X →ᵇ β) := ⟨(dist · 0)⟩

theorem norm_def : ‖f‖ = dist f 0 := rfl

/-- The norm of a bounded continuous function is the supremum of `‖f x‖`.
We use `sInf` to ensure that the definition works if `X` has no elements. -/
theorem norm_eq (f : X →ᵇ β) : ‖f‖ = sInf { C : ℝ | 0 ≤ C ∧ ∀ x : X, ‖f x‖ ≤ C } := by
  simp [norm_def, BoundedContinuousFunction.dist_eq]

/-- We do not need the `0 ≤ C` condition in the formula for `‖f‖` as a `sInf`. -/
theorem norm_eq_sInf_norm_le : ‖f‖ = sInf { C : ℝ | ∀ x : X, ‖f x‖ ≤ C } := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨a⟩⟩
  · simp [norm_def, dist_zero_of_empty]
  rw [norm_eq]
  congr
  ext
  simp only [and_iff_right_iff_imp]
  exact fun h' => le_trans (norm_nonneg (f a)) (h' a)

@[deprecated (since := "2026-11-04")] alias norm_eq_of_nonempty := norm_eq_sInf_norm_le

@[simp]
theorem norm_eq_zero_of_empty [IsEmpty X] : ‖f‖ = 0 :=
  dist_zero_of_empty

theorem norm_coe_le_norm (x : X) : ‖f x‖ ≤ ‖f‖ :=
  calc
    ‖f x‖ = dist (f x) ((0 : X →ᵇ β) x) := by simp [dist_zero_right]
    _ ≤ ‖f‖ := dist_coe_le_dist _

lemma neg_norm_le_apply (f : X →ᵇ ℝ) (x : X) :
    -‖f‖ ≤ f x := (abs_le.mp (norm_coe_le_norm f x)).1

lemma apply_le_norm (f : X →ᵇ ℝ) (x : X) :
    f x ≤ ‖f‖ := (abs_le.mp (norm_coe_le_norm f x)).2

theorem dist_le_two_norm' {f : γ → β} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (x y : γ) :
    dist (f x) (f y) ≤ 2 * C :=
  calc
    dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
    _ ≤ C + C := add_le_add (hC x) (hC y)
    _ = 2 * C := (two_mul _).symm

/-- Distance between the images of any two points is at most twice the norm of the function. -/
theorem dist_le_two_norm (x y : X) : dist (f x) (f y) ≤ 2 * ‖f‖ :=
  dist_le_two_norm' f.norm_coe_le_norm x y

variable {f}

/-- The norm of a function is controlled by the supremum of the pointwise norms. -/
theorem norm_le (C0 : (0 : ℝ) ≤ C) : ‖f‖ ≤ C ↔ ∀ x : X, ‖f x‖ ≤ C := by
  simpa using! @dist_le _ _ _ _ f 0 _ C0

theorem norm_le_of_nonempty [Nonempty X] {f : X →ᵇ β} {M : ℝ} : ‖f‖ ≤ M ↔ ∀ x, ‖f x‖ ≤ M := by
  simp_rw [norm_def, ← dist_zero_right]
  exact dist_le_iff_of_nonempty

theorem norm_lt_iff_of_compact [CompactSpace X] {f : X →ᵇ β} {M : ℝ} (M0 : 0 < M) :
    ‖f‖ < M ↔ ∀ x, ‖f x‖ < M := by
  simp_rw [norm_def, ← dist_zero_right]
  exact dist_lt_iff_of_compact M0

theorem norm_lt_iff_of_nonempty_compact [Nonempty X] [CompactSpace X] {f : X →ᵇ β} {M : ℝ} :
    ‖f‖ < M ↔ ∀ x, ‖f x‖ < M := by
  simp_rw [norm_def, ← dist_zero_right]
  exact dist_lt_iff_of_nonempty_compact

variable (f)

/-- Norm of `const X b` is less than or equal to `‖b‖`. If `X` is nonempty,
then it is equal to `‖b‖`. -/
theorem norm_const_le (b : β) : ‖const X b‖ ≤ ‖b‖ :=
  (norm_le (norm_nonneg b)).2 fun _ => le_rfl

@[simp]
theorem norm_const_eq [h : Nonempty X] (b : β) : ‖const X b‖ = ‖b‖ :=
  le_antisymm (norm_const_le b) <| h.elim fun x => (const X b).norm_coe_le_norm x

/-- Constructing a bounded continuous function from a uniformly bounded continuous
function taking values in a normed group. -/
def ofNormedAddCommGroup {X : Type u} {E : Type v} [TopologicalSpace X] [SeminormedAddCommGroup E]
    (f : X → E) (Hf : Continuous f) (C : ℝ) (H : ∀ x, ‖f x‖ ≤ C) : X →ᵇ E :=
  ⟨⟨fun n => f n, Hf⟩, ⟨_, dist_le_two_norm' H⟩⟩

@[simp]
theorem coe_ofNormedAddCommGroup {X : Type u} {E : Type v} [TopologicalSpace X]
    [SeminormedAddCommGroup E] (f : X → E) (Hf : Continuous f) (C : ℝ) (H : ∀ x, ‖f x‖ ≤ C) :
    (ofNormedAddCommGroup f Hf C H : X → E) = f := rfl

theorem norm_ofNormedAddCommGroup_le {f : X → β} (hfc : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ x, ‖f x‖ ≤ C) : ‖ofNormedAddCommGroup f hfc C hfC‖ ≤ C :=
  (norm_le hC).2 hfC

/-- Constructing a bounded continuous function from a uniformly bounded
function on a discrete space, taking values in a normed group. -/
def ofNormedAddCommGroupDiscrete {X : Type u} {E : Type v} [TopologicalSpace X] [DiscreteTopology X]
    [SeminormedAddCommGroup E] (f : X → E) (C : ℝ) (H : ∀ x, norm (f x) ≤ C) : X →ᵇ E :=
  ofNormedAddCommGroup f continuous_of_discreteTopology C H

@[simp]
theorem coe_ofNormedAddCommGroupDiscrete {X : Type u} {E : Type v} [TopologicalSpace X]
    [DiscreteTopology X] [SeminormedAddCommGroup E] (f : X → E) (C : ℝ) (H : ∀ x, ‖f x‖ ≤ C) :
    (ofNormedAddCommGroupDiscrete f C H : X → E) = f := rfl

/-- Taking the pointwise norm of a bounded continuous function with values in a
`SeminormedAddCommGroup` yields a bounded continuous function with values in ℝ. -/
def normComp : X →ᵇ ℝ :=
  f.comp norm lipschitzWith_one_norm

@[simp]
theorem coe_normComp : (f.normComp : X → ℝ) = norm ∘ f := rfl

@[simp]
theorem norm_normComp : ‖f.normComp‖ = ‖f‖ := by
  simp only [norm_eq, coe_normComp, norm_norm, Function.comp]

theorem bddAbove_range_norm_comp : BddAbove <| Set.range <| norm ∘ f :=
  (@isBounded_range _ _ _ _ f.normComp).bddAbove

theorem norm_eq_iSup_norm : ‖f‖ = ⨆ x : X, ‖f x‖ := by
  simp_rw [norm_def, dist_eq_iSup, FunLike.coe_zero, Pi.zero_apply, dist_zero_right]

/-- If `‖(1 : β)‖ = 1`, then `‖(1 : X →ᵇ β)‖ = 1` if `X` is nonempty. -/
instance instNormOneClass [Nonempty X] [One β] [NormOneClass β] : NormOneClass (X →ᵇ β) where
  norm_one := by simp only [norm_eq_iSup_norm, FunLike.coe_one, Pi.one_apply, norm_one, ciSup_const]

/-- The pointwise opposite of a bounded continuous function is again bounded continuous. -/
noncomputable instance : Neg (X →ᵇ β) :=
  ⟨fun f =>
    ofNormedAddCommGroup (-f) f.continuous.neg ‖f‖ fun x =>
      norm_neg ((⇑f) x) ▸ f.norm_coe_le_norm x⟩

instance : IsNegApply (X →ᵇ β) where

@[deprecated (since := "2026-10-20")] alias coe_neg := FunLike.coe_neg

@[deprecated (since := "2026-10-20")] protected alias neg_apply := neg_apply

@[simp]
theorem mkOfCompact_neg [CompactSpace X] (f : C(X, β)) : mkOfCompact (-f) = -mkOfCompact f := rfl

@[simp]
theorem mkOfCompact_sub [CompactSpace X] (f g : C(X, β)) :
    mkOfCompact (f - g) = mkOfCompact f - mkOfCompact g := rfl

@[simp]
theorem coe_zsmulRec : ∀ z, ⇑(zsmulRec (· • ·) z f) = z • ⇑f
  | Int.ofNat n => by rw [zsmulRec, Int.ofNat_eq_natCast, FunLike.coe_smul, natCast_zsmul]
  | Int.negSucc n => by rw [zsmulRec, negSucc_zsmul, FunLike.coe_neg, FunLike.coe_smul]

instance instSMulInt : SMul ℤ (X →ᵇ β) where
  smul n f :=
    { toContinuousMap := n • f.toContinuousMap
      map_bounded' := by simpa using (zsmulRec (· • ·) n f).map_bounded' }

instance : IsSMulApply ℤ (X →ᵇ β) where

@[deprecated (since := "2026-10-20")] alias coe_zsmul := FunLike.coe_smul

@[deprecated (since := "2026-10-20")] alias zsmul_apply := smul_apply

noncomputable instance instAddCommGroup : AddCommGroup (X →ᵇ β) :=
  fast_instance% FunLike.addCommGroup

noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup (X →ᵇ β) where
  dist_eq f g := by simp only [norm_eq, dist_eq, dist_eq_norm_neg_add, add_apply, neg_apply]

noncomputable instance instNormedAddCommGroup {X β} [TopologicalSpace X] [NormedAddCommGroup β] :
    NormedAddCommGroup (X →ᵇ β) :=
  { instSeminormedAddCommGroup with
    eq_of_dist_eq_zero }

theorem nnNorm_def : ‖f‖₊ = nnDist f 0 := rfl

@[deprecated (since := "2026-10-31")] alias nnnorm_def := nnNorm_def

theorem nnNorm_coe_le_nnNorm (x : X) : ‖f x‖₊ ≤ ‖f‖₊ :=
  norm_coe_le_norm _ _

@[deprecated (since := "2026-10-31")] alias nnnorm_coe_le_nnnorm := nnNorm_coe_le_nnNorm

theorem nnDist_le_two_nnNorm (x y : X) : nnDist (f x) (f y) ≤ 2 * ‖f‖₊ :=
  dist_le_two_norm _ _ _

@[deprecated (since := "2026-10-31")] alias nndist_le_two_nnnorm := nnDist_le_two_nnNorm

/-- The `nnNorm` of a function is controlled by the supremum of the pointwise `nnNorm`s. -/
theorem nnNorm_le (C : ℝ≥0) : ‖f‖₊ ≤ C ↔ ∀ x : X, ‖f x‖₊ ≤ C :=
  norm_le C.val_nonneg

@[deprecated (since := "2026-10-31")] alias nnnorm_le := nnNorm_le

theorem nnNorm_const_le (b : β) : ‖const X b‖₊ ≤ ‖b‖₊ :=
  norm_const_le _

@[deprecated (since := "2026-10-31")] alias nnnorm_const_le := nnNorm_const_le

@[simp]
theorem nnNorm_const_eq [Nonempty X] (b : β) : ‖const X b‖₊ = ‖b‖₊ :=
  Nonneg.ext <| norm_const_eq _

@[deprecated (since := "2026-10-31")] alias nnnorm_const_eq := nnNorm_const_eq

theorem nnNorm_eq_iSup_nnNorm : ‖f‖₊ = ⨆ x : X, ‖f x‖₊ :=
  Nonneg.ext <| (norm_eq_iSup_norm f).trans <| by simp_rw [val_eq_coe, NNReal.coe_iSup, coe_nnNorm]

@[deprecated (since := "2026-10-31")] alias nnnorm_eq_iSup_nnnorm := nnNorm_eq_iSup_nnNorm

theorem eNorm_eq_iSup_eNorm : ‖f‖ₑ = ⨆ x, ‖f x‖ₑ := by
  simpa only [← edist_zero_right] using! edist_eq_iSup

@[deprecated (since := "2026-11-06")] alias enorm_eq_iSup_enorm := eNorm_eq_iSup_eNorm

theorem abs_sub_coe_le_dist : ‖f x - g x‖ ≤ dist f g := by
  rw [dist_eq_norm]
  exact (f - g).norm_coe_le_norm x

@[deprecated (since := "2026-06-03")] alias abs_diff_coe_le_dist := abs_sub_coe_le_dist

theorem coe_le_coe_add_dist {f g : X →ᵇ ℝ} : f x ≤ g x + dist f g :=
  sub_le_iff_le_add'.1 (abs_le.1 <| @dist_coe_le_dist _ _ _ _ f g x).2

theorem norm_compContinuous_le [TopologicalSpace γ] (f : X →ᵇ β) (g : C(γ, X)) :
    ‖f.compContinuous g‖ ≤ ‖f‖ :=
  ((lipschitz_compContinuous g).dist_le_mul f 0).trans <| by
    rw [NNReal.coe_one, one_mul, dist_zero_right]

end NormedAddCommGroup

section NormedSpace

variable {𝕜 : Type*}
variable [TopologicalSpace X] [SeminormedAddCommGroup β]
variable {f g : X →ᵇ β} {x : X} {C : ℝ}

instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 β] : NormedSpace 𝕜 (X →ᵇ β) :=
  ⟨fun c f => by
    refine norm_ofNormedAddCommGroup_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    exact fun x =>
      norm_smul c (f x) ▸ mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)⟩

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 β]

section compLeftContinuousBounded

variable [SeminormedAddCommGroup γ] [NormedSpace 𝕜 γ]

variable (X) in
-- TODO does this work in the `IsBoundedSMul` setting, too?
/-- Postcomposition of bounded continuous functions into a normed module by a continuous linear map
is a continuous linear map.
Upgraded version of `ContinuousLinearMap.compLeftContinuous`, similar to `LinearMap.compLeft`. -/
protected noncomputable def _root_.ContinuousLinearMap.compLeftContinuousBounded (g : β →L[𝕜] γ) :
    (X →ᵇ β) →L[𝕜] X →ᵇ γ :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ofNormedAddCommGroup (g ∘ f) (g.continuous.comp f.continuous) (‖g‖ * ‖f‖) fun x =>
          g.le_opNorm_of_le (f.norm_coe_le_norm x)
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp } ‖g‖ fun f =>
        norm_ofNormedAddCommGroup_le _ (mul_nonneg (norm_nonneg g) (norm_nonneg f))
          (fun x => by exact g.le_opNorm_of_le (f.norm_coe_le_norm x))

@[simp]
theorem _root_.ContinuousLinearMap.compLeftContinuousBounded_apply (g : β →L[𝕜] γ) (f : X →ᵇ β)
    (x : X) : (g.compLeftContinuousBounded X f) x = g (f x) := rfl

end compLeftContinuousBounded

section compContinuousCLM

variable {𝕜 : Type*}

section NormedField

variable [TopologicalSpace γ] [NormedField 𝕜] [NormedSpace 𝕜 β]

variable (β 𝕜) in
/-- Precomposition with a continuous map is a continuous linear map from bounded continuous
functions to bounded continuous functions. -/
noncomputable def compContinuousCLM (g : C(γ, X)) : (X →ᵇ β) →L[𝕜] γ →ᵇ β :=
  LinearMap.mkContinuous
    { toFun f := f.compContinuous g,
      map_add' := by intros; ext; simp,
      map_smul' := by intros; ext; simp }
    1 (by simpa using norm_compContinuous_le · g)

@[simp]
theorem compContinuousCLM_apply (f : X →ᵇ β) (g : C(γ, X)) :
  f.compContinuousCLM β 𝕜 g = f.compContinuous g := rfl

end NormedField

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 β] [SeminormedAddCommGroup γ]

theorem norm_compContinuousCLM_le_one (g : C(γ, X)) : ‖compContinuousCLM β 𝕜 g‖ ≤ 1 := by
  refine (compContinuousCLM β 𝕜 g).opNorm_le_bound zero_le_one (fun x ↦ ?_)
  simpa using norm_compContinuous_le x g

end NontriviallyNormedField

end compContinuousCLM

end NormedSpace

section NormedRing

variable [TopologicalSpace X] {R : Type*}

section NonUnital

section Seminormed

variable [NonUnitalSeminormedRing R]

noncomputable instance instNonUnitalRing : NonUnitalRing (X →ᵇ R) :=
  fast_instance% FunLike.nonUnitalRing

noncomputable instance instNonUnitalSeminormedRing : NonUnitalSeminormedRing (X →ᵇ R) where
  __ := instSeminormedAddCommGroup
  __ := instNonUnitalRing
  norm_mul_le f g := norm_ofNormedAddCommGroup_le _ (by positivity)
    (fun x ↦ (norm_mul_le _ _).trans <| mul_le_mul
      (norm_coe_le_norm f x) (norm_coe_le_norm g x) (norm_nonneg _) (norm_nonneg _))

/-- If the product of bounded continuous functions is zero, then the norm of their sum is the
maximum of their norms. -/
lemma norm_add_eq_max [IsCancelMulZero R] {f g : X →ᵇ R} (h : f * g = 0) :
    ‖f + g‖ = max ‖f‖ ‖g‖ := by
  have hfg : ∀ x, f x = 0 ∨ g x = 0 := by simpa [DFunLike.ext_iff, mul_eq_zero] using h
  have hfg' x : ‖(f + g) x‖ = max ‖f x‖ ‖g x‖ := by obtain (h | h) := hfg x <;> simp [h]
  have key (c : ℝ) (hc : 0 ≤ c) : ‖f + g‖ ≤ c ↔ max ‖f‖ ‖g‖ ≤ c := by
    simp_rw [norm_le hc, hfg', max_le_iff, norm_le hc, forall_and]
  exact le_antisymm (by rw [key]; positivity) (by rw [← key]; positivity)

/-- If the product of bounded continuous functions is zero, then the norm of their sum is the
maximum of their norms. -/
lemma nnNorm_add_eq_max [IsCancelMulZero R] {f g : X →ᵇ R} (h : f * g = 0) :
    ‖f + g‖₊ = max ‖f‖₊ ‖g‖₊ :=
  NNReal.eq <| norm_add_eq_max h

@[deprecated (since := "2026-10-31")] alias nnnorm_add_eq_max := nnNorm_add_eq_max

lemma norm_sub_eq_max [IsCancelMulZero R] {f g : X →ᵇ R} (h : f * g = 0) :
    ‖f - g‖ = max ‖f‖ ‖g‖ := by
  simpa [sub_eq_add_neg] using norm_add_eq_max (f := f) (g := -g) (by simpa)

lemma nnNorm_sub_eq_max [IsCancelMulZero R] {f g : X →ᵇ R} (h : f * g = 0) :
    ‖f - g‖₊ = max ‖f‖₊ ‖g‖₊ :=
  NNReal.eq <| norm_sub_eq_max h

@[deprecated (since := "2026-10-31")] alias nnnorm_sub_eq_max := nnNorm_sub_eq_max

open scoped Function in
/-- If the pairwise products of bounded continuous functions are all zero, then the norm of their
sum is the maximum of their norms. -/
lemma nnNorm_sum_eq_sup [IsCancelMulZero R] {ι : Type*} {f : ι → (X →ᵇ R)} (s : Finset ι)
    (h : Pairwise ((· * · = 0) on f)) :
    ‖∑ i ∈ s, f i‖₊ = s.sup (‖f ·‖₊) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    suffices f j * ∑ i ∈ s, f i = 0 by simpa [hj, ← ih] using nnNorm_add_eq_max this
    simpa [Finset.mul_sum] using Finset.sum_eq_zero fun i hi ↦ h (by grind)

@[deprecated (since := "2026-10-31")] alias nnnorm_sum_eq_sup := nnNorm_sum_eq_sup

end Seminormed

noncomputable instance instNonUnitalSeminormedCommRing [NonUnitalSeminormedCommRing R] :
    NonUnitalSeminormedCommRing (X →ᵇ R) where
  mul_comm _ _ := ext fun _ ↦ mul_comm ..

noncomputable instance instNonUnitalNormedRing [NonUnitalNormedRing R] :
    NonUnitalNormedRing (X →ᵇ R) where
  __ := instNonUnitalSeminormedRing
  __ := instNormedAddCommGroup

noncomputable instance instNonUnitalNormedCommRing [NonUnitalNormedCommRing R] :
    NonUnitalNormedCommRing (X →ᵇ R) where
  mul_comm := mul_comm

end NonUnital

section Seminormed

variable [SeminormedRing R]

@[simp]
theorem coe_npowRec (f : X →ᵇ R) : ∀ n, ⇑(npowRec n f) = (⇑f) ^ n
  | 0 => by rw [npowRec, pow_zero, FunLike.coe_one]
  | n + 1 => by rw [npowRec, pow_succ, FunLike.coe_mul, coe_npowRec f n]

instance hasNatPow : Pow (X →ᵇ R) ℕ where
  pow f n :=
    { toContinuousMap := f.toContinuousMap ^ n
      map_bounded' := by simpa [coe_npowRec] using (npowRec n f).map_bounded' }

instance : IsPowApply ℕ (X →ᵇ R) where

instance : NatCast (X →ᵇ R) :=
  ⟨fun n => BoundedContinuousFunction.const _ n⟩

instance : IsNatCastApply (X →ᵇ R) where

@[deprecated (since := "2026-10-20")] alias coe_natCast := FunLike.coe_natCast

@[simp, norm_cast]
theorem coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : X →ᵇ R) : X → R) = ofNat(n) :=
  rfl

instance : IntCast (X →ᵇ R) :=
  ⟨fun n => BoundedContinuousFunction.const _ n⟩

instance : IsIntCastApply (X →ᵇ R) where

@[deprecated (since := "2026-10-20")] alias coe_intCast := FunLike.coe_intCast

noncomputable instance instRing : Ring (X →ᵇ R) := fast_instance% FunLike.ring

noncomputable instance instSeminormedRing : SeminormedRing (X →ᵇ R) where
  __ := instRing
  __ := instNonUnitalSeminormedRing

/-- Composition on the left by a (lipschitz-continuous) homomorphism of topological semirings, as a
`RingHom`. Similar to `RingHom.compLeftContinuous`. -/
@[simps!]
protected def _root_.RingHom.compLeftContinuousBounded (X : Type*)
    [TopologicalSpace X] [SeminormedRing β] [SeminormedRing γ]
    (g : β →+* γ) {C : NNReal} (hg : LipschitzWith C g) : (X →ᵇ β) →+* (X →ᵇ γ) :=
  { g.toMonoidHom.compLeftContinuousBounded X hg,
    g.toAddMonoidHom.compLeftContinuousBounded X hg with }

end Seminormed

noncomputable instance instNormedRing [NormedRing R] : NormedRing (X →ᵇ R) where
  __ := instRing
  __ := instNonUnitalNormedRing

end NormedRing

section NormedCommRing

variable [TopologicalSpace X] {R : Type*}

noncomputable instance instCommRing [SeminormedCommRing R] : CommRing (X →ᵇ R) :=
  fast_instance% FunLike.commRing

noncomputable instance instSeminormedCommRing [SeminormedCommRing R] :
    SeminormedCommRing (X →ᵇ R) where
  __ := instCommRing
  __ := instNonUnitalSeminormedRing

noncomputable instance instNormedCommRing [NormedCommRing R] : NormedCommRing (X →ᵇ R) where
  __ := instSeminormedCommRing
  __ := instNormedAddCommGroup

end NormedCommRing

section NonUnitalAlgebra

-- these hypotheses could be generalized if we generalize `IsBoundedSMul` to `Bornology`.
variable {𝕜 : Type*} [PseudoMetricSpace 𝕜] [TopologicalSpace X] [NonUnitalSeminormedRing β]
variable [Zero 𝕜] [SMul 𝕜 β] [IsBoundedSMul 𝕜 β]

instance [IsScalarTower 𝕜 β β] : IsScalarTower 𝕜 (X →ᵇ β) (X →ᵇ β) where
  smul_assoc _ _ _ := ext fun _ ↦ smul_mul_assoc ..

instance [SMulCommClass 𝕜 β β] : SMulCommClass 𝕜 (X →ᵇ β) (X →ᵇ β) where
  smul_comm _ _ _ := ext fun _ ↦ (mul_smul_comm ..).symm

instance [SMulCommClass 𝕜 β β] : SMulCommClass (X →ᵇ β) 𝕜 (X →ᵇ β) where
  smul_comm _ _ _ := ext fun _ ↦ mul_smul_comm ..

end NonUnitalAlgebra

section NormedAlgebra

variable {𝕜 : Type*} [NormedField 𝕜] [TopologicalSpace X]
variable [NormedRing γ] [NormedAlgebra 𝕜 γ]

/-- `BoundedContinuousFunction.const` as a `RingHom`. -/
def C : 𝕜 →+* X →ᵇ γ where
  toFun := fun c : 𝕜 => const X ((algebraMap 𝕜 γ) c)
  map_one' := ext fun _ => (algebraMap 𝕜 γ).map_one
  map_mul' _ _ := ext fun _ => (algebraMap 𝕜 γ).map_mul _ _
  map_zero' := ext fun _ => (algebraMap 𝕜 γ).map_zero
  map_add' _ _ := ext fun _ => (algebraMap 𝕜 γ).map_add _ _

instance instAlgebra : Algebra 𝕜 (X →ᵇ γ) where
  algebraMap := C
  commutes' _ _ := ext fun _ ↦ Algebra.commutes' _ _
  smul_def' _ _ := ext fun _ ↦ Algebra.smul_def' _ _

@[deprecated algebraMap_apply +typeChanged (since := "2026-10-27")]
protected theorem algebraMap_apply (k : 𝕜) (a : X) : algebraMap 𝕜 (X →ᵇ γ) k a = k • (1 : γ) := by
  simp [Algebra.algebraMap_eq_smul_one]

instance instNormedAlgebra : NormedAlgebra 𝕜 (X →ᵇ γ) where
  __ := instAlgebra
  __ := instNormedSpace

variable (𝕜)

/-- Composition on the left by a (lipschitz-continuous) homomorphism of topological `R`-algebras,
as an `AlgHom`. Similar to `AlgHom.compLeftContinuous`. -/
@[simps!]
protected def AlgHom.compLeftContinuousBounded [NormedRing β] [NormedAlgebra 𝕜 β]
    (g : β →ₐ[𝕜] γ) {C : NNReal} (hg : LipschitzWith C g) : (X →ᵇ β) →ₐ[𝕜] (X →ᵇ γ) :=
  { g.toRingHom.compLeftContinuousBounded X hg with
    commutes' := fun _ => DFunLike.ext _ _ fun _ => g.commutes' _ }

/-- The algebra-homomorphism forgetting that a bounded continuous function is bounded. -/
@[simps]
def toContinuousMapₐ : (X →ᵇ γ) →ₐ[𝕜] C(X, γ) where
  toFun := toContinuousMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma toContinuousMapₐ_apply_apply (f : X →ᵇ γ) (a : X) : f.toContinuousMapₐ 𝕜 a = f a := rfl

@[simp]
theorem coe_toContinuousMapₐ (f : X →ᵇ γ) : (f.toContinuousMapₐ 𝕜 : X → γ) = f := rfl

variable {𝕜} [SeminormedAddCommGroup β] [NormedSpace 𝕜 β]

/-! ## Structure as normed module over scalar functions

If `β` is a normed `𝕜`-space, then we show that the space of bounded continuous
functions from `X` to `β` is naturally a module over the algebra of bounded continuous
functions from `X` to `𝕜`. -/

noncomputable instance instSMul' : SMul (X →ᵇ 𝕜) (X →ᵇ β) where
  smul f g :=
    ofNormedAddCommGroup (fun x => f x • g x) (f.continuous.smul g.continuous) (‖f‖ * ‖g‖) fun x =>
      calc
        ‖f x • g x‖ ≤ ‖f x‖ * ‖g x‖ := norm_smul_le _ _
        _ ≤ ‖f‖ * ‖g‖ :=
          mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)

noncomputable instance instModule' : Module (X →ᵇ 𝕜) (X →ᵇ β) :=
  Module.ofMinimalAxioms
      (fun c _ _ => ext fun a => smul_add (c a) _ _)
      (fun _ _ _ => ext fun _ => add_smul _ _ _)
      (fun _ _ _ => ext fun _ => mul_smul _ _ _)
      (fun f => ext fun x => one_smul 𝕜 (f x))

/- TODO: When `NormedModule` has been added to `Analysis.Normed.Module.Basic`, this
shows that the space of bounded continuous functions from `X` to `β` is naturally a normed
module over the algebra of bounded continuous functions from `X` to `𝕜`. -/
instance : IsBoundedSMul (X →ᵇ 𝕜) (X →ᵇ β) :=
  IsBoundedSMul.of_norm_smul_le fun _ _ =>
    norm_ofNormedAddCommGroup_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _

end NormedAlgebra

section NormedLatticeOrderedGroup

variable [TopologicalSpace X]
  [NormedAddCommGroup β] [Lattice β] [HasSolidNorm β] [IsOrderedAddMonoid β]

instance instPartialOrder : PartialOrder (X →ᵇ β) :=
  PartialOrder.lift (fun f => f.toFun) (by simp [Injective])

instance instSup : Max (X →ᵇ β) where
  max f g :=
    { toFun := f ⊔ g
      continuous_toFun := f.continuous.sup g.continuous
      map_bounded' := by
        obtain ⟨C₁, hf⟩ := f.bounded
        obtain ⟨C₂, hg⟩ := g.bounded
        refine ⟨C₁ + C₂, fun x y ↦ ?_⟩
        simp_rw [dist_eq_norm_sub] at hf hg ⊢
        exact (norm_sup_sub_sup_le_add_norm _ _ _ _).trans (add_le_add (hf _ _) (hg _ _)) }

instance instInf : Min (X →ᵇ β) where
  min f g :=
    { toFun := f ⊓ g
      continuous_toFun := f.continuous.inf g.continuous
      map_bounded' := by
        obtain ⟨C₁, hf⟩ := f.bounded
        obtain ⟨C₂, hg⟩ := g.bounded
        refine ⟨C₁ + C₂, fun x y ↦ ?_⟩
        simp_rw [dist_eq_norm_sub] at hf hg ⊢
        exact (norm_inf_sub_inf_le_add_norm _ _ _ _).trans (add_le_add (hf _ _) (hg _ _)) }

@[simp, norm_cast] lemma coe_sup (f g : X →ᵇ β) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g := rfl

@[simp, norm_cast] lemma coe_inf (f g : X →ᵇ β) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := rfl

instance instSemilatticeSup : SemilatticeSup (X →ᵇ β) := fast_instance%
  DFunLike.coe_injective.semilatticeSup _ .rfl .rfl coe_sup

instance instSemilatticeInf : SemilatticeInf (X →ᵇ β) := fast_instance%
  DFunLike.coe_injective.semilatticeInf _ .rfl .rfl coe_inf

instance instLattice : Lattice (X →ᵇ β) := fast_instance%
  DFunLike.coe_injective.lattice _ .rfl .rfl coe_sup coe_inf

@[simp, norm_cast] lemma coe_abs (f : X →ᵇ β) : ⇑|f| = |⇑f| := rfl
@[simp, norm_cast] lemma coe_posPart (f : X →ᵇ β) : ⇑f⁺ = (⇑f)⁺ := rfl
@[simp, norm_cast] lemma coe_negPart (f : X →ᵇ β) : ⇑f⁻ = (⇑f)⁻ := rfl

instance instHasSolidNorm : HasSolidNorm (X →ᵇ β) :=
  { solid := by
      intro f g h
      have i1 : ∀ t, ‖f t‖ ≤ ‖g t‖ := fun t => HasSolidNorm.solid (h t)
      rw [norm_le (norm_nonneg _)]
      exact fun t => (i1 t).trans (norm_coe_le_norm g t) }

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (X →ᵇ β) where
  add_le_add_left f g h₁ h t := by simpa using h₁ _

end NormedLatticeOrderedGroup

section NonnegativePart

variable [TopologicalSpace X]

/-- The nonnegative part of a bounded continuous `ℝ`-valued function as a bounded
continuous `ℝ≥0`-valued function. -/
def nnrealPart (f : X →ᵇ ℝ) : X →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.comp _ (show LipschitzWith 1 Real.toNNReal from lipschitzWith_posPart) f

@[simp]
theorem nnrealPart_coeFn_eq (f : X →ᵇ ℝ) : ⇑f.nnrealPart = Real.toNNReal ∘ ⇑f := rfl

/-- The absolute value of a bounded continuous `ℝ`-valued function as a bounded
continuous `ℝ≥0`-valued function. -/
def nnNorm (f : X →ᵇ ℝ) : X →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.comp _
    (show LipschitzWith 1 fun x : ℝ => ‖x‖₊ from lipschitzWith_one_norm) f

@[deprecated (since := "2026-10-31")] alias nnnorm := nnNorm

@[simp]
theorem nnNorm_coeFn_eq (f : X →ᵇ ℝ) : ⇑f.nnNorm = NNNorm.nnNorm ∘ ⇑f := rfl

@[deprecated (since := "2026-10-31")] alias nnnorm_coeFn_eq := nnNorm_coeFn_eq

-- TODO: Use `posPart` and `negPart` here
/-- Decompose a bounded continuous function to its positive and negative parts. -/
theorem self_eq_nnrealPart_sub_nnrealPart_neg (f : X →ᵇ ℝ) :
    ⇑f = (↑) ∘ f.nnrealPart - (↑) ∘ (-f).nnrealPart := by
  funext x
  simp

/-- Express the absolute value of a bounded continuous function in terms of its
positive and negative parts. -/
theorem abs_self_eq_nnrealPart_add_nnrealPart_neg (f : X →ᵇ ℝ) :
    abs ∘ ⇑f = (↑) ∘ f.nnrealPart + (↑) ∘ (-f).nnrealPart := by
  funext x
  simp

end NonnegativePart

section

variable {X : Type*} [TopologicalSpace X]

-- TODO: `f + const _ ‖f‖` is just `f⁺`
lemma add_norm_nonneg (f : X →ᵇ ℝ) :
    0 ≤ f + const _ ‖f‖ := by
  intro x
  simp only [ContinuousMap.toFun_eq_coe, coe_toContinuousMap, zero_apply, add_apply, const_apply]
  linarith [(abs_le.mp (norm_coe_le_norm f x)).1]

lemma norm_sub_nonneg (f : X →ᵇ ℝ) :
    0 ≤ const _ ‖f‖ - f := by
  intro x
  simp only [ContinuousMap.toFun_eq_coe, coe_toContinuousMap, zero_apply, sub_apply, const_apply,
    sub_nonneg]
  linarith [(abs_le.mp (norm_coe_le_norm f x)).2]

end

end BoundedContinuousFunction
