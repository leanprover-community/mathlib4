/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# The enveloping C⋆-algebra of a Banach ⋆-algebra

A _C⋆-seminorm_ on a ⋆-algebra `A` is a submultiplicative seminorm `p` with
`p (star a * a) = p a * p a`. On a Banach ⋆-algebra every C⋆-seminorm is bounded by the norm, so
there is a largest one, and the completion of `A` for it is the enveloping C⋆-algebra
`CStarEnvelope A`.

## Main definitions and results

* `CStarSeminorm.Completion p`: the C⋆-algebra associated with a C⋆-seminorm `p`.
* `CStarEnvelope A`: the enveloping C⋆-algebra of a Banach ⋆-algebra `A`.
* `CStarEnvelope.liftEquiv`: ⋆-homomorphisms from `A` into a C⋆-algebra `B` correspond to
  ⋆-homomorphisms from `CStarEnvelope A` into `B`.

## Implementation notes

The largest C⋆-seminorm is a supremum over C⋆-seminorms rather than over ⋆-representations, so
that the universal property holds for C⋆-algebras in any universe.

## TODO

* Generalize `UniformSpace.Completion.mul` and `UniformSpace.Completion.ring` to non-unital rings,
  and move the star structure on completions to its own file.

## References

* {cite "bourbaki2007b"}[N. Bourbaki, _Théories spectrales_], Chapitre I, §6.
-/

@[expose] public section

namespace NonUnitalStarAlgHom

variable {F A B : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedStarGroup A]
  [NormedSpace ℂ A] [CompleteSpace A] [NonUnitalCStarAlgebra B] [FunLike F A B]
  [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

open NonUnitalIsometricContinuousFunctionalCalculus in
theorem norm_apply_le_of_completeSpace (φ : F) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  -- The norm of `φ (star a * a)` is attained on its quasispectrum, which is contained in the
  -- quasispectrum of `star a * a`.
  have hc : IsStarNormal (φ (star a * a)) := ((IsSelfAdjoint.star_mul_self a).map φ).isStarNormal
  obtain ⟨x, hx, hx'⟩ := (isGreatest_norm_quasispectrum (𝕜 := ℂ) _ hc).1
  refine (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_
  calc ‖φ a‖ * ‖φ a‖ = ‖φ (star a * a)‖ := by rw [map_mul, map_star, CStarRing.norm_star_mul_self]
    _ = ‖x‖ := hx'.symm
    _ ≤ ‖star a * a‖ :=
      quasispectrum.norm_le_norm_of_mem (NonUnitalAlgHom.quasispectrum_apply_subset φ _ hx)
    _ ≤ ‖a‖ * ‖a‖ := by simpa using norm_mul_le (star a) a

end NonUnitalStarAlgHom

/-! ### Algebraic structure on completions -/

namespace UniformSpace.Completion

section Star

variable {α : Type*} [SeminormedAddCommGroup α] [StarAddMonoid α] [NormedStarGroup α]

noncomputable instance : Star (Completion α) := ⟨Completion.map star⟩

theorem coe_star (a : α) : ((star a : α) : Completion α) = star (a : Completion α) :=
  (map_coe star_isometry.uniformContinuous a).symm

instance : ContinuousStar (Completion α) := ⟨continuous_map⟩

noncomputable instance : InvolutiveStar (Completion α) where
  star_involutive x := induction_on x (isClosed_eq (by fun_prop) continuous_id) fun a ↦ by
    rw [← coe_star, ← coe_star, star_star]

noncomputable instance : StarAddMonoid (Completion α) where
  star_add x y := induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun a b ↦ by
    rw [← coe_add, ← coe_star, ← coe_star, ← coe_star, ← coe_add, star_add]

instance : NormedStarGroup (Completion α) where
  norm_star_le x := induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun a ↦ by
    rw [← coe_star, norm_coe, norm_coe, norm_star]

instance {𝕜 : Type*} [NormedField 𝕜] [Star 𝕜] [NormedSpace 𝕜 α] [StarModule 𝕜 α] :
    StarModule 𝕜 (Completion α) where
  star_smul c x := induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ by
    rw [← coe_smul, ← coe_star, ← coe_star, ← coe_smul, star_smul]

end Star

namespace NonUnital

variable {α : Type*} [NonUnitalSeminormedRing α]

/-- The multiplication on the completion of a non-unital seminormed ring. -/
noncomputable abbrev instMul : Mul (Completion α) :=
  ⟨Function.curry <| (isDenseInducing_coe.prodMap isDenseInducing_coe).extend
    ((↑) ∘ Function.uncurry (· * ·))⟩

attribute [local instance] instMul

theorem coe_mul (a b : α) : ((a * b : α) : Completion α) = a * b :=
  ((isDenseInducing_coe.prodMap isDenseInducing_coe).extend_eq
    ((continuous_coe α).comp continuous_mul) (a, b)).symm

theorem instContinuousMul : ContinuousMul (Completion α) where
  continuous_mul := by
    let m := (AddMonoidHom.mul : α →+ α →+ α).compr₂ toCompl
    have : Continuous fun p : α × α ↦ m p.1 p.2 := (continuous_coe α).comp continuous_mul
    have di : IsDenseInducing (toCompl : α → Completion α) := isDenseInducing_coe
    exact (di.extend_Z_bilin di this :)

attribute [local instance] instContinuousMul

/-- The completion of a non-unital seminormed ring is a non-unital ring. -/
noncomputable abbrev instNonUnitalRing : NonUnitalRing (Completion α) where
  __ : AddCommGroup (Completion α) := inferInstance
  __ : Mul (Completion α) := inferInstance
  zero_mul a := induction_on a (isClosed_eq (by fun_prop) continuous_const) fun a ↦ by
    rw [← coe_zero, ← coe_mul, zero_mul]
  mul_zero a := induction_on a (isClosed_eq (by fun_prop) continuous_const) fun a ↦ by
    rw [← coe_zero, ← coe_mul, mul_zero]
  mul_assoc a b c := induction_on₃ a b c (isClosed_eq (by fun_prop) (by fun_prop))
    fun a b c ↦ by rw [← coe_mul, ← coe_mul, ← coe_mul, ← coe_mul, mul_assoc]
  left_distrib a b c := induction_on₃ a b c (isClosed_eq (by fun_prop) (by fun_prop))
    fun a b c ↦ by rw [← coe_add, ← coe_mul, ← coe_mul, ← coe_mul, ← coe_add, mul_add]
  right_distrib a b c := induction_on₃ a b c (isClosed_eq (by fun_prop) (by fun_prop))
    fun a b c ↦ by rw [← coe_add, ← coe_mul, ← coe_mul, ← coe_mul, ← coe_add, add_mul]

attribute [local instance] instNonUnitalRing

/-- The completion of a non-unital seminormed ring is a non-unital normed ring. -/
noncomputable abbrev instNonUnitalNormedRing : NonUnitalNormedRing (Completion α) where
  __ : NormedAddCommGroup (Completion α) := inferInstance
  __ : NonUnitalRing (Completion α) := inferInstance
  norm_mul_le x y := induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun a b ↦ by
    simpa only [← coe_mul, norm_coe] using norm_mul_le a b

attribute [local instance] instNonUnitalNormedRing

theorem instIsScalarTower {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 α] [IsScalarTower 𝕜 α α] :
    IsScalarTower 𝕜 (Completion α) (Completion α) where
  smul_assoc c x y := induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun a b ↦ by
    rw [smul_eq_mul, smul_eq_mul, ← coe_smul, ← coe_mul, ← coe_mul, ← coe_smul, smul_mul_assoc]

theorem instSMulCommClass {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 α] [SMulCommClass 𝕜 α α] :
    SMulCommClass 𝕜 (Completion α) (Completion α) where
  smul_comm c x y := induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun a b ↦ by
    rw [smul_eq_mul, smul_eq_mul, ← coe_smul, ← coe_mul, ← coe_mul, ← coe_smul, mul_smul_comm]

variable [StarRing α] [NormedStarGroup α]

/-- The completion of a non-unital seminormed ⋆-ring is a ⋆-ring. -/
noncomputable abbrev instStarRing : StarRing (Completion α) where
  __ : StarAddMonoid (Completion α) := inferInstance
  star_mul x y := induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun a b ↦ by
    rw [← coe_mul, ← coe_star, ← coe_star, ← coe_star, ← coe_mul, star_mul]

attribute [local instance] instStarRing

theorem cstarRing (h : ∀ a : α, ‖star a * a‖ = ‖a‖ * ‖a‖) : CStarRing (Completion α) where
  norm_mul_self_le x := induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun a ↦ by
    rw [← coe_star, ← coe_mul, norm_coe, norm_coe, h]

end NonUnital

end UniformSpace.Completion

/-- A C⋆-seminorm on a ⋆-algebra `A` is a submultiplicative seminorm `p` satisfying the
C⋆-identity `p (star a * a) = p a * p a`. -/
structure CStarSeminorm (A : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A]
    extends Seminorm ℂ A where
  map_mul_le' (a b : A) : toFun (a * b) ≤ toFun a * toFun b
  map_star_mul_self' (a : A) : toFun (star a * a) = toFun a * toFun a

namespace CStarSeminorm

section Basic

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]

instance : FunLike (CStarSeminorm A) A ℝ where
  coe p := p.toFun
  coe_injective p q h := by
    obtain ⟨p, _, _⟩ := p
    obtain ⟨q, _, _⟩ := q
    congr
    exact DFunLike.coe_injective h

instance : SeminormClass (CStarSeminorm A) ℂ A where
  map_zero p := p.map_zero'
  map_add_le_add p := p.add_le'
  map_neg_eq_map p := p.neg'
  map_smul_eq_mul p := p.smul'

@[ext]
theorem ext {p q : CStarSeminorm A} (h : ∀ a, p a = q a) : p = q :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toSeminorm (p : CStarSeminorm A) : ⇑p.toSeminorm = p :=
  rfl

theorem map_mul_le (p : CStarSeminorm A) (a b : A) : p (a * b) ≤ p a * p b :=
  p.map_mul_le' a b

theorem map_star_mul_self (p : CStarSeminorm A) (a : A) : p (star a * a) = p a * p a :=
  p.map_star_mul_self' a

theorem le_map_star (p : CStarSeminorm A) (a : A) : p a ≤ p (star a) := by
  rcases (apply_nonneg p a).eq_or_lt with h | h
  · exact h ▸ apply_nonneg p _
  · refine le_of_mul_le_mul_right ?_ h
    rw [← p.map_star_mul_self]
    exact p.map_mul_le _ _

theorem map_star (p : CStarSeminorm A) (a : A) : p (star a) = p a :=
  le_antisymm (by simpa using p.le_map_star (star a)) (p.le_map_star a)

noncomputable instance : Zero (CStarSeminorm A) where
  zero :=
    { (0 : Seminorm ℂ A) with
      map_mul_le' _ _ := (mul_zero 0).ge
      map_star_mul_self' _ := (mul_zero 0).symm }

@[simp]
theorem zero_apply (a : A) : (0 : CStarSeminorm A) a = 0 :=
  rfl

noncomputable instance : Inhabited (CStarSeminorm A) := ⟨0⟩

instance : PartialOrder (CStarSeminorm A) :=
  PartialOrder.lift _ DFunLike.coe_injective

theorem le_def {p q : CStarSeminorm A} : p ≤ q ↔ ∀ a, p a ≤ q a :=
  Pi.le_def

end Basic

section Completion

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]

/-- The ⋆-algebra `A` equipped with the C⋆-seminorm `p`. -/
@[nolint unusedArguments]
def WithSeminorm (_p : CStarSeminorm A) : Type _ := A

namespace WithSeminorm

variable (p : CStarSeminorm A)

instance : NonUnitalRing (WithSeminorm p) := inferInstanceAs (NonUnitalRing A)
instance : StarRing (WithSeminorm p) := inferInstanceAs (StarRing A)
instance : Module ℂ (WithSeminorm p) := inferInstanceAs (Module ℂ A)
instance [IsScalarTower ℂ A A] : IsScalarTower ℂ (WithSeminorm p) (WithSeminorm p) :=
  inferInstanceAs (IsScalarTower ℂ A A)
instance [SMulCommClass ℂ A A] : SMulCommClass ℂ (WithSeminorm p) (WithSeminorm p) :=
  inferInstanceAs (SMulCommClass ℂ A A)
instance [StarModule ℂ A] : StarModule ℂ (WithSeminorm p) := inferInstanceAs (StarModule ℂ A)

/-- The identity map from `A` to `WithSeminorm p`. -/
def toWith : A ≃⋆ₐ[ℂ] WithSeminorm p := StarAlgEquiv.refl ℂ A

noncomputable instance : SeminormedAddCommGroup (WithSeminorm p) :=
  fast_instance%
    (p.toAddGroupSeminorm : AddGroupSeminorm (WithSeminorm p)).toSeminormedAddCommGroup

theorem norm_toWith (a : A) : ‖toWith p a‖ = p a :=
  rfl

noncomputable instance : NonUnitalSeminormedRing (WithSeminorm p) where
  __ : SeminormedAddCommGroup (WithSeminorm p) := inferInstance
  __ : NonUnitalRing (WithSeminorm p) := inferInstance
  norm_mul_le := p.map_mul_le

noncomputable instance : NormedSpace ℂ (WithSeminorm p) where
  norm_smul_le c x := (map_smul_eq_mul p c x).le

instance : NormedStarGroup (WithSeminorm p) where
  norm_star_le x := (p.map_star x).le

theorem norm_star_mul_self (x : WithSeminorm p) : ‖star x * x‖ = ‖x‖ * ‖x‖ :=
  p.map_star_mul_self x

end WithSeminorm

/-- The C⋆-algebra associated with a C⋆-seminorm `p`: the completion of `A` for `p`. -/
def Completion (p : CStarSeminorm A) : Type _ :=
  UniformSpace.Completion (WithSeminorm p)

open UniformSpace.Completion

attribute [local instance] NonUnital.instMul NonUnital.instContinuousMul
  NonUnital.instNonUnitalRing NonUnital.instNonUnitalNormedRing NonUnital.instIsScalarTower
  NonUnital.instSMulCommClass NonUnital.instStarRing

variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] (p : CStarSeminorm A)

noncomputable instance : NonUnitalCStarAlgebra p.Completion :=
  ({ NonUnital.cstarRing (WithSeminorm.norm_star_mul_self p) with } :
    NonUnitalCStarAlgebra (UniformSpace.Completion (WithSeminorm p)))

/-- The canonical ⋆-homomorphism from `A` into `p.Completion`. -/
noncomputable def ι : A →⋆ₙₐ[ℂ] p.Completion where
  toFun a := (WithSeminorm.toWith p a : UniformSpace.Completion (WithSeminorm p))
  map_smul' c a := coe_smul c (WithSeminorm.toWith p a)
  map_zero' := coe_zero
  map_add' a b := coe_add (WithSeminorm.toWith p a) (WithSeminorm.toWith p b)
  map_mul' a b := NonUnital.coe_mul (WithSeminorm.toWith p a) (WithSeminorm.toWith p b)
  map_star' a := coe_star (WithSeminorm.toWith p a)

@[simp]
theorem norm_ι (a : A) : ‖p.ι a‖ = p a :=
  norm_coe (WithSeminorm.toWith p a)

theorem denseRange_ι : DenseRange p.ι :=
  denseRange_coe.comp (WithSeminorm.toWith p).surjective.denseRange (continuous_coe _)

end Completion

section Banach

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedStarGroup A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] [CompleteSpace A]

theorem le_norm (p : CStarSeminorm A) (a : A) : p a ≤ ‖a‖ :=
  p.norm_ι a ▸ NonUnitalStarAlgHom.norm_apply_le_of_completeSpace p.ι a

theorem bddAbove_range_toSeminorm :
    BddAbove (Set.range fun p : CStarSeminorm A ↦ p.toSeminorm) :=
  ⟨normSeminorm ℂ A, Set.forall_mem_range.2 fun p ↦ Seminorm.le_def.2 p.le_norm⟩

theorem le_iSup_apply (p : CStarSeminorm A) (a : A) : p a ≤ ⨆ q : CStarSeminorm A, q a :=
  le_ciSup ⟨‖a‖, Set.forall_mem_range.2 fun q ↦ q.le_norm a⟩ p

variable (A) in
/-- The largest C⋆-seminorm on a Banach ⋆-algebra `A`. -/
noncomputable def universal : CStarSeminorm A where
  toSeminorm := ⨆ p : CStarSeminorm A, p.toSeminorm
  map_mul_le' a b := by
    change (⨆ p : CStarSeminorm A, p.toSeminorm) (a * b) ≤
      (⨆ p : CStarSeminorm A, p.toSeminorm) a * (⨆ p : CStarSeminorm A, p.toSeminorm) b
    simp only [Seminorm.iSup_apply bddAbove_range_toSeminorm, coe_toSeminorm]
    refine ciSup_le fun p ↦ (p.map_mul_le a b).trans ?_
    exact mul_le_mul (le_iSup_apply p a) (le_iSup_apply p b) (apply_nonneg _ _)
      ((apply_nonneg p a).trans (le_iSup_apply p a))
  map_star_mul_self' a := by
    change (⨆ p : CStarSeminorm A, p.toSeminorm) (star a * a) =
      (⨆ p : CStarSeminorm A, p.toSeminorm) a * (⨆ p : CStarSeminorm A, p.toSeminorm) a
    simp only [Seminorm.iSup_apply bddAbove_range_toSeminorm, coe_toSeminorm]
    set U := fun x : A ↦ ⨆ q : CStarSeminorm A, q x
    have hU (x : A) : 0 ≤ U x := Real.iSup_nonneg fun q ↦ apply_nonneg q x
    refine le_antisymm (ciSup_le fun p ↦ ?_) ?_
    · rw [p.map_star_mul_self]
      exact mul_self_le_mul_self (apply_nonneg p a) (le_iSup_apply p a)
    · -- `p a = √(p (star a * a)) ≤ √(U (star a * a))` for every `p`.
      rw [← sq, ← Real.le_sqrt (hU a) (hU _)]
      refine ciSup_le fun p ↦ ?_
      rw [← Real.sqrt_mul_self (apply_nonneg p a), ← p.map_star_mul_self]
      exact Real.sqrt_le_sqrt (le_iSup_apply p _)

theorem universal_apply (a : A) : universal A a = ⨆ p : CStarSeminorm A, p a :=
  Seminorm.iSup_apply bddAbove_range_toSeminorm

theorem le_universal (p : CStarSeminorm A) : p ≤ universal A :=
  le_def.2 fun a ↦ (universal_apply a).symm ▸ le_iSup_apply p a

theorem universal_le_norm (a : A) : universal A a ≤ ‖a‖ :=
  (universal A).le_norm a

end Banach

end CStarSeminorm

/-! ### The enveloping C⋆-algebra -/

variable (A : Type*) [NonUnitalNormedRing A] [StarRing A] [NormedStarGroup A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] [CompleteSpace A]

/-- The enveloping C⋆-algebra of a Banach ⋆-algebra `A`: the completion of `A` for its largest
C⋆-seminorm. -/
def CStarEnvelope : Type _ :=
  (CStarSeminorm.universal A).Completion

namespace CStarEnvelope

noncomputable instance : NonUnitalCStarAlgebra (CStarEnvelope A) :=
  inferInstanceAs (NonUnitalCStarAlgebra (CStarSeminorm.universal A).Completion)

variable {A}

/-- The canonical ⋆-homomorphism from `A` into its enveloping C⋆-algebra. -/
noncomputable def ι : A →⋆ₙₐ[ℂ] CStarEnvelope A :=
  (CStarSeminorm.universal A).ι

theorem norm_ι (a : A) : ‖ι a‖ = CStarSeminorm.universal A a :=
  (CStarSeminorm.universal A).norm_ι a

theorem norm_ι_le (a : A) : ‖ι a‖ ≤ ‖a‖ :=
  (norm_ι a).trans_le (CStarSeminorm.universal_le_norm a)

theorem denseRange_ι : DenseRange (ι : A → CStarEnvelope A) :=
  (CStarSeminorm.universal A).denseRange_ι

variable {B : Type*} [NonUnitalCStarAlgebra B]

/-- The C⋆-seminorm `a ↦ ‖φ a‖` defined by a ⋆-homomorphism into a C⋆-algebra. -/
noncomputable def _root_.NonUnitalStarAlgHom.cstarSeminorm (φ : A →⋆ₙₐ[ℂ] B) :
    CStarSeminorm A where
  toFun a := ‖φ a‖
  map_zero' := by simp
  add_le' a b := by simpa using norm_add_le (φ a) (φ b)
  neg' a := by simp
  smul' c a := by simp [norm_smul]
  map_mul_le' a b := by simpa using norm_mul_le (φ a) (φ b)
  map_star_mul_self' a := by rw [map_mul, map_star, CStarRing.norm_star_mul_self]

theorem norm_apply_le (φ : A →⋆ₙₐ[ℂ] B) (a : A) : ‖φ a‖ ≤ CStarSeminorm.universal A a :=
  CStarSeminorm.le_def.1 (CStarSeminorm.le_universal φ.cstarSeminorm) a

theorem uniformContinuous_lift (φ : A →⋆ₙₐ[ℂ] B) :
    UniformContinuous fun x : CStarSeminorm.WithSeminorm (CStarSeminorm.universal A) ↦
      φ ((CStarSeminorm.WithSeminorm.toWith _).symm x) := by
  refine (LipschitzWith.mk_one fun x y ↦ ?_).uniformContinuous
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  exact norm_apply_le φ _

/-- Auxiliary definition for `CStarEnvelope.lift`. -/
noncomputable def liftFun (φ : A →⋆ₙₐ[ℂ] B) : CStarEnvelope A → B :=
  UniformSpace.Completion.extension fun x ↦ φ ((CStarSeminorm.WithSeminorm.toWith _).symm x)

@[fun_prop]
theorem continuous_liftFun (φ : A →⋆ₙₐ[ℂ] B) : Continuous (liftFun φ) :=
  UniformSpace.Completion.continuous_extension

theorem liftFun_ι (φ : A →⋆ₙₐ[ℂ] B) (a : A) : liftFun φ (ι a) = φ a :=
  UniformSpace.Completion.extension_coe (uniformContinuous_lift φ) _

/-- The extension of a ⋆-homomorphism into a C⋆-algebra to the enveloping C⋆-algebra. -/
noncomputable def lift (φ : A →⋆ₙₐ[ℂ] B) : CStarEnvelope A →⋆ₙₐ[ℂ] B where
  toFun := liftFun φ
  map_smul' c x := denseRange_ι.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
    fun a ↦ by rw [← map_smul, liftFun_ι, liftFun_ι, map_smul, MonoidHom.id_apply]
  map_zero' := by simpa using liftFun_ι φ 0
  map_add' x y := denseRange_ι.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b ↦ by rw [← map_add, liftFun_ι, liftFun_ι, liftFun_ι, map_add]) x y
  map_mul' x y := denseRange_ι.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b ↦ by rw [← map_mul, liftFun_ι, liftFun_ι, liftFun_ι, map_mul]) x y
  map_star' x := denseRange_ι.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
    fun a ↦ by rw [← map_star, liftFun_ι, liftFun_ι, map_star]

@[simp]
theorem lift_ι (φ : A →⋆ₙₐ[ℂ] B) (a : A) : lift φ (ι a) = φ a :=
  liftFun_ι φ a

theorem lift_comp_ι (φ : A →⋆ₙₐ[ℂ] B) : (lift φ).comp ι = φ :=
  NonUnitalStarAlgHom.ext (lift_ι φ)

open scoped CStarAlgebra in
theorem ext_ι {ψ₁ ψ₂ : CStarEnvelope A →⋆ₙₐ[ℂ] B} (h : ∀ a, ψ₁ (ι a) = ψ₂ (ι a)) : ψ₁ = ψ₂ :=
  NonUnitalStarAlgHom.ext fun x ↦
    denseRange_ι.induction_on x (isClosed_eq (map_continuous ψ₁) (map_continuous ψ₂)) h

/-- The universal property of the enveloping C⋆-algebra. -/
@[simps]
noncomputable def liftEquiv : (A →⋆ₙₐ[ℂ] B) ≃ (CStarEnvelope A →⋆ₙₐ[ℂ] B) where
  toFun := lift
  invFun ψ := ψ.comp ι
  left_inv := lift_comp_ι
  right_inv ψ := ext_ι fun a ↦ lift_ι (ψ.comp ι) a

end CStarEnvelope
