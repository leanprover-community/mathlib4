/-
Copyright (c) 2024 Antoine Chambert-Loir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Tensor Product of (multivariate) polynomial rings

Let `Semiring R`, `Algebra R S` and `Module R N`.

* `MvPolynomial.rTensor` gives the linear equivalence
  `MvPolynomial σ S ⊗[R] N ≃ₗ[R] (σ →₀ ℕ) →₀ (S ⊗[R] N)` characterized,
  for `p : MvPolynomial σ S`, `n : N` and `d : σ →₀ ℕ`, by
  `rTensor (p ⊗ₜ[R] n) d = (coeff d p) ⊗ₜ[R] n`
* `MvPolynomial.scalarRTensor` gives the linear equivalence
  `MvPolynomial σ R ⊗[R] N ≃ₗ[R] (σ →₀ ℕ) →₀ N`
  such that `MvPolynomial.scalarRTensor (p ⊗ₜ[R] n) d = coeff d p • n`
  for `p : MvPolynomial σ R`, `n : N` and `d : σ →₀ ℕ`, by
* `MvPolynomial.rTensorAlgHom`, the algebra morphism from the tensor product
  of a polynomial algebra by an algebra to a polynomial algebra
* `MvPolynomial.rTensorAlgEquiv`, `MvPolynomial.scalarRTensorAlgEquiv`,
  the tensor product of a polynomial algebra by an algebra
  is algebraically equivalent to a polynomial algebra

## TODO

* `MvPolynomial.rTensor` could be phrased in terms of `AddMonoidAlgebra`, and
  `MvPolynomial.rTensor` then has `smul` by the polynomial algebra.
* `MvPolynomial.rTensorAlgHom` and `MvPolynomial.scalarRTensorAlgEquiv`
  are morphisms for the algebra structure by `MvPolynomial σ R`.
-/

@[expose] public section

universe u v

noncomputable section

namespace MvPolynomial

open TensorProduct

open LinearMap

variable {R : Type u} {N : Type v} [CommSemiring R]

variable {σ ι : Type*}

variable {S : Type*} [CommSemiring S] [Algebra R S]

section Algebra

variable [CommSemiring N] [Algebra R N]

/-- The algebra morphism from a tensor product of a polynomial algebra
  by an algebra to a polynomial algebra -/
noncomputable def rTensorAlgEquiv : S ⊗[R] MvPolynomial σ N ≃ₐ[S] MvPolynomial σ (S ⊗[R] N) :=
  AddMonoidAlgebra.rTensorEquivAlgEquiv R ..

@[deprecated (since := "2026-06-18")] alias rTensorAlgHom := rTensorAlgEquiv

@[simp]
lemma coeff_rTensorAlgEquiv_tmul (s : S) (p : MvPolynomial σ N) (d : σ →₀ ℕ) :
    (rTensorAlgEquiv (s ⊗ₜ[R] p)).coeff d = s ⊗ₜ[R] p.coeff d := by
  simp [rTensorAlgEquiv, ← tmul_eq_smul_one_tmul]

lemma coeff_rTensorAlgEquiv_monomial_tmul [DecidableEq σ] (e : σ →₀ ℕ) (s : S) (n : N)
    (d : σ →₀ ℕ) :
    (rTensorAlgEquiv (s ⊗ₜ[R] monomial e n)).coeff d = if e = d then s ⊗ₜ[R] n else 0 := by
  simp [tmul_ite]

@[deprecated "Now a syntactic tautology" (since := "2026-06-18")]
lemma rTensorAlgEquiv_apply (x : N ⊗[R] MvPolynomial σ S) :
    rTensorAlgEquiv x = rTensorAlgHom x := rfl

/-- The tensor product of the polynomial algebra by an algebra
  is algebraically equivalent to a polynomial algebra with
  coefficients in that algebra -/
noncomputable def scalarRTensorAlgEquiv : N ⊗[R] MvPolynomial σ R ≃ₐ[N] MvPolynomial σ N :=
  AddMonoidAlgebra.scalarTensorEquiv R N

variable (R)
variable (A : Type*) [CommSemiring A] [Algebra R A]

/-- Tensoring `MvPolynomial σ R` on the left by an `R`-algebra `A` is algebraically
equivalent to `MvPolynomial σ A`. -/
noncomputable def algebraTensorAlgEquiv :
    A ⊗[R] MvPolynomial σ R ≃ₐ[A] MvPolynomial σ A :=
  AddMonoidAlgebra.scalarTensorEquiv ..

@[simp]
lemma algebraTensorAlgEquiv_tmul (a : A) (p : MvPolynomial σ R) :
    algebraTensorAlgEquiv R A (a ⊗ₜ p) = a • MvPolynomial.map (algebraMap R A) p :=
  AddMonoidAlgebra.scalarTensorEquiv_tmul ..

@[simp]
lemma algebraTensorAlgEquiv_symm_X (s : σ) :
    (algebraTensorAlgEquiv R A).symm (X s) = 1 ⊗ₜ X s :=
  AddMonoidAlgebra.scalarTensorEquiv_symm_single ..

@[simp]
lemma algebraTensorAlgEquiv_symm_monomial (m : σ →₀ ℕ) (a : A) :
    (algebraTensorAlgEquiv R A).symm (monomial m a) = a ⊗ₜ monomial m 1 :=
  AddMonoidAlgebra.scalarTensorEquiv_symm_single ..

@[simp]
lemma algebraTensorAlgEquiv_symm_C (a : A) :
    (algebraTensorAlgEquiv (σ := σ) R A).symm (C a) = a ⊗ₜ 1 := by
  simpa using algebraTensorAlgEquiv_symm_monomial R A 0 a

@[simp]
lemma algebraTensorAlgEquiv_symm_comp_aeval :
    ((algebraTensorAlgEquiv (σ := σ) R A).symm.toAlgHom.restrictScalars R).comp
      (MvPolynomial.mapAlgHom (R := R) (S₁ := R) (S₂ := A) (Algebra.ofId R A)) =
      Algebra.TensorProduct.includeRight := by
  ext; simp [mapAlgHom, algebraTensorAlgEquiv, X, monomial]

@[simp]
lemma algebraTensorAlgEquiv_symm_map (x : MvPolynomial σ R) :
    (algebraTensorAlgEquiv R A).symm (map (algebraMap R A) x) = 1 ⊗ₜ x :=
  congr($(algebraTensorAlgEquiv_symm_comp_aeval R A) x)

lemma aeval_one_tmul (f : σ → S) (p : MvPolynomial σ R) :
    (aeval fun x ↦ (1 ⊗ₜ[R] f x : N ⊗[R] S)) p = 1 ⊗ₜ[R] (aeval f) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [algHom_C, Algebra.TensorProduct.algebraMap_apply]
    rw [← mul_one ((algebraMap R N) a), ← Algebra.smul_def, smul_tmul, Algebra.smul_def, mul_one]
  | add p q hp hq => simp [hp, hq, tmul_add]
  | mul_X p i h => simp [h]

variable (S σ ι) in
/-- `S[X] ⊗[R] R[Y] ≃ S[X, Y]` -/
def tensorEquivSum :
    MvPolynomial σ S ⊗[R] MvPolynomial ι R ≃ₐ[S] MvPolynomial (σ ⊕ ι) S :=
  ((algebraTensorAlgEquiv _ _).restrictScalars _).trans
    ((sumAlgEquiv _ _ _).symm.trans (renameEquiv _ (.sumComm ι σ)))

variable {R}

attribute [local simp] Algebra.smul_def

@[simp] lemma tensorEquivSum_X_tmul_one (i) :
    tensorEquivSum R σ ι S (.X i ⊗ₜ 1) = .X (.inl i) := by
  simp [tensorEquivSum, algebraTensorAlgEquiv, sumAlgEquiv, renameEquiv, rename, X, X, C, monomial]

@[simp] lemma tensorEquivSum_C_tmul_one (r) :
    tensorEquivSum R σ ι S (.C r ⊗ₜ 1) = .C r := by
  simp [tensorEquivSum, algebraTensorAlgEquiv, sumAlgEquiv, renameEquiv, rename, C, monomial]

@[simp] lemma tensorEquivSum_one_tmul_X (i) :
    tensorEquivSum R σ ι S (1 ⊗ₜ .X i) = .X (.inr i) := by
  simp [tensorEquivSum, algebraTensorAlgEquiv, sumAlgEquiv, renameEquiv, rename, X, C, monomial]

@[simp] lemma tensorEquivSum_one_tmul_C (r) :
    tensorEquivSum R σ ι S (1 ⊗ₜ .C r) = .C (algebraMap R S r) := by
  simp [tensorEquivSum, algebraTensorAlgEquiv, sumAlgEquiv, renameEquiv, rename, C, monomial]

@[simp] lemma tensorEquivSum_C_tmul_C (r : R) (s : S) :
    tensorEquivSum R σ ι S (.C s ⊗ₜ .C r) = .C (r • s) := by
  simp [tensorEquivSum, algebraTensorAlgEquiv, sumAlgEquiv, renameEquiv, rename, C, monomial,
    mul_comm]

@[simp] lemma tensorEquivSum_X_tmul_X (i j) :
    tensorEquivSum R σ ι S (.X i ⊗ₜ .X j) = .X (.inl i) * .X (.inr j) := by
  simp [tensorEquivSum, algebraTensorAlgEquiv, sumAlgEquiv, renameEquiv, rename, X, C, monomial,
    Finsupp.mapDomain_add, add_comm]

section Pushout

attribute [local instance] algebraMvPolynomial

instance : Algebra.IsPushout R S (MvPolynomial σ R) (MvPolynomial σ S) :=
  AddMonoidAlgebra.instIsPushout

instance : Algebra.IsPushout R (MvPolynomial σ R) S (MvPolynomial σ S) := .symm inferInstance

end Pushout

end Algebra

end MvPolynomial

end
