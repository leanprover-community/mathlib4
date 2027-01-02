/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing.Basic

/-!
# Scalarization of vector-valued reproducing kernel Hilbert spaces

A vector-valued RKHS `H` of functions `X → V` can be seen as a scalar-valued RKHS of functions
`X × V → 𝕜` via `f ↦ ((x, v) ↦ ⟪v, f x⟫)`. Its kernel is the *scalarization*
`((x, v), (y, u)) ↦ ⟪v, K x y u⟫` of the kernel `K` of `H`.

## Main definitions

* `Matrix.scalarize`: the scalar kernel `((x, v), (y, u)) ↦ ⟪v, K x y u⟫` associated to
  an operator-valued kernel `K`.
* `RKHS.Scalarization`: a vector-valued RKHS `H` viewed as a scalar-valued RKHS.
* `RKHS.scalarizeEquiv`: the isometric equivalence between a vector-valued RKHS and any
  scalar-valued RKHS whose kernel is the scalarization of its kernel.

## Main results

* `RKHS.scalarize_kernel`: the scalarization of the kernel is the Gram matrix of the kernel
  functions.
* `Matrix.PosSemidef.scalarize`: the scalarization of a positive semidefinite kernel is positive
  semidefinite.
* `RKHS.Scalarization.scalarKernel_scalarization`: the scalar kernel of `Scalarization H` is the
  scalarization of the kernel of `H`.
-/

public noncomputable section

open ContinuousLinearMap InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [RKHS 𝕜 H X V]
variable {K : Matrix X X (V →L[𝕜] V)}

namespace Matrix

/-- The scalarization of an operator-valued kernel `K : Matrix X X (V →L[𝕜] V)` is the scalar
kernel on `X × V` with entries `((x, v), (y, u)) ↦ ⟪v, K x y u⟫`. -/
@[expose]
def scalarize (K : Matrix X X (V →L[𝕜] V)) : Matrix (X × V) (X × V) 𝕜 :=
  .of fun (x, v) (y, u) ↦ ⟪v, K x y u⟫_𝕜

@[simp]
lemma scalarize_apply (K : Matrix X X (V →L[𝕜] V)) (x y : X) (u v : V) :
    K.scalarize (x, v) (y, u) = ⟪v, K x y u⟫_𝕜 :=
  rfl

lemma scalarize_injective :
    Function.Injective (Matrix.scalarize : Matrix X X (V →L[𝕜] V) → _) := by
  intro _ _ h
  ext
  refine ext_inner_left 𝕜 fun v ↦ ?_
  rw [← Matrix.scalarize_apply, ← Matrix.scalarize_apply, h]

@[simp]
lemma scalarize_inj_iff {K L : Matrix X X (V →L[𝕜] V)} :
    K.scalarize = L.scalarize ↔ K = L :=
  Matrix.scalarize_injective.eq_iff

@[simp]
lemma scalarize_zero : (0 : Matrix X X (V →L[𝕜] V)).scalarize = 0 := by
  ext ⟨⟩ ⟨⟩
  simp

@[simp]
lemma scalarize_add (K L : Matrix X X (V →L[𝕜] V)) :
    (K + L).scalarize = K.scalarize + L.scalarize := by
  ext ⟨⟩ ⟨⟩
  simp [inner_add_right]

@[simp]
lemma scalarize_neg (K : Matrix X X (V →L[𝕜] V)) : (-K).scalarize = -K.scalarize := by
  ext ⟨⟩ ⟨⟩
  simp [inner_neg_right]

@[simp]
lemma scalarize_sub (K L : Matrix X X (V →L[𝕜] V)) :
    (K - L).scalarize = K.scalarize - L.scalarize := by
  ext ⟨⟩ ⟨⟩
  simp [inner_sub_right]

@[simp]
lemma scalarize_smul (c : 𝕜) (K : Matrix X X (V →L[𝕜] V)) :
    (c • K).scalarize = c • K.scalarize := by
  ext ⟨⟩ ⟨⟩
  simp [inner_smul_right]

@[simp]
lemma scalarize_eq_zero_iff : K.scalarize = 0 ↔ K = 0 := by
  rw [← scalarize_zero, scalarize_inj_iff]

variable [CompleteSpace V]

lemma scalarize_conjTranspose (K : Matrix X X (V →L[𝕜] V)) : Kᴴ.scalarize = K.scalarizeᴴ := by
  ext
  rw [conjTranspose_apply, scalarize_apply, scalarize_apply, conjTranspose_apply, star_eq_adjoint,
    adjoint_inner_right, RCLike.star_def, inner_conj_symm]

/-- The scalarization of a Hermitian kernel is Hermitian. -/
theorem IsHermitian.scalarize (hK : K.IsHermitian) : K.scalarize.IsHermitian := by
  ext
  rw [Matrix.conjTranspose_apply, Matrix.scalarize_apply, Matrix.scalarize_apply,
    ← hK.apply, star_eq_adjoint, adjoint_inner_right, RCLike.star_def, inner_conj_symm]

@[simp]
theorem isHermitian_scalarize_iff : K.scalarize.IsHermitian ↔ K.IsHermitian := by
  rw [IsHermitian, IsHermitian, ← scalarize_conjTranspose, scalarize_inj_iff]

end Matrix

namespace RKHS

variable (H) in
/-- The feature map `(x, v) ↦ (f ↦ ⟪v, f x⟫)`. -/
@[expose]
def scalarFeatureMap : X × V → H →L[𝕜] 𝕜 := fun (x, v) ↦ innerSL 𝕜 v ∘L eval H x

@[simp]
lemma scalarFeatureMap_apply (x : X) (v : V) (f : H) :
    scalarFeatureMap H (x, v) f = ⟪v, f x⟫_𝕜 :=
  rfl

lemma ker_featureOperator_scalarFeatureMap : (featureOperator (scalarFeatureMap H)).ker = ⊥ := by
  refine LinearMap.ker_eq_bot.mpr fun f g h ↦ ext fun x ↦ ext_inner_left 𝕜 fun v ↦ ?_
  exact congr_fun h (x, v)

lemma orthogonal_ker_featureOperator_scalarFeatureMap :
    (featureOperator (scalarFeatureMap H)).kerᗮ = ⊤ := by
  rw [ker_featureOperator_scalarFeatureMap, Submodule.bot_orthogonal_eq_top]

variable [CompleteSpace H] [CompleteSpace V]

/-- The scalarization of the kernel is the Gram matrix of the kernel functions. -/
lemma scalarize_kernel :
    (kernel H).scalarize = .gram 𝕜 fun (x, v) ↦ kerFun H x v := by
  ext
  rw [Matrix.scalarize_apply, Matrix.gram_apply, kerFun_inner, kerFun_apply]

open scoped ComplexOrder in
theorem _root_.Matrix.PosSemidef.scalarize {K : Matrix X X (V →L[𝕜] V)}
    (hK : K.PosSemidef) : K.scalarize.PosSemidef := by
  have : Fact K.PosSemidef := ⟨hK⟩
  rw [← OfKernel.kernel_ofKernel (K := K), scalarize_kernel]
  exact Matrix.posSemidef_gram 𝕜 _

open scoped ComplexOrder in
instance [Fact K.PosSemidef] : Fact K.scalarize.PosSemidef := ⟨(Fact.out : K.PosSemidef).scalarize⟩

variable (H) in
/-- The vector-valued RKHS `H` of functions `X → V` viewed as a scalar-valued RKHS of functions
`X × V → 𝕜` via `f ↦ ((x, v) ↦ ⟪v, f x⟫)`. -/
abbrev Scalarization := OfFeatureMap (scalarFeatureMap H)

namespace Scalarization

@[simp]
lemma scalarKernel_scalarization : scalarKernel (Scalarization H) = (kernel H).scalarize := by
  ext ⟨x, v⟩ ⟨y, u⟩
  rw [scalarKernel_apply, OfFeatureMap.kernel_ofFeatureMap]
  simp [scalarFeatureMap, kernel_apply, kerFun_eq_adjoint_eval, adjoint_comp,
    adjoint_innerSL_apply]

end Scalarization

open Scalarization

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']
variable [RKHS 𝕜 H' (X × V) 𝕜]

/-- A vector-valued RKHS `H` is isometrically isomorphic to any scalar-valued RKHS `H'`
whose (scalar) kernel is the scalarization of the kernel of `H`.

The linear isometric equivalence between `H` and its scalarization is
`scalarizeEquiv scalarKernel_scalarization.symm`. -/
def scalarizeEquiv (h : (kernel H).scalarize = scalarKernel H') :
    H ≃ₗᵢ[𝕜] H' :=
  ((LinearIsometryEquiv.ofTop _ _ orthogonal_ker_featureOperator_scalarFeatureMap).symm.trans
    (featureOperator (scalarFeatureMap H)).ker.quotientEquivOrthogonal.symm).trans
    (equiv (scalarKernel_eq_iff.mp (scalarKernel_scalarization.trans h)))

@[simp]
theorem scalarizeEquiv_apply (h : (kernel H).scalarize = scalarKernel H') (f : H) (x : X) (v : V) :
    scalarizeEquiv h f (x, v) = ⟪v, f x⟫_𝕜 := by
  simp [scalarizeEquiv, scalarFeatureMap]

@[simp]
theorem scalarizeEquiv_kerFun (h : (kernel H).scalarize = scalarKernel H') (x : X) (v : V) :
    scalarizeEquiv h (kerFun H x v) = kerFun H' (x, v) 1 := by
  ext ⟨y, u⟩
  simp [← scalarKernel_apply, ← h]

end RKHS
