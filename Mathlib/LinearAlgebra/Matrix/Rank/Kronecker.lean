/-
Copyright (c) 2026 Miguel Torres Pérez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel Torres Pérez
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Rank of a Kronecker product

This file shows that, over a field, the rank of the Kronecker product of two matrices is the
product of their ranks. The index types of the matrices are arbitrary.

## Main results

* `TensorProduct.finrank_range_map`: over a field, the range of `TensorProduct.map f g` has
  dimension `finrank (range f) * finrank (range g)`.
* `TensorProduct.piScalarRightHom_injective`: for a free `R`-module `N`, the natural map
  `N ⊗[R] (ι → R) → (ι → N)` is injective, for any index type `ι`.
* `Matrix.rank_kronecker`: over a field, `(A ⊗ₖ B).rank = A.rank * B.rank`.

## Implementation notes

`Matrix.rank` is the dimension of the span of the columns, so no finiteness of the index types is
needed. The columns of `A ⊗ₖ B` are the images of the pure tensors of a column of `B` and a
column of `A` under the natural map `(p → K) ⊗[K] (m → K) → (m × p → K)`, which is injective by
`TensorProduct.piScalarRightHom_injective`. A matrix whose columns span a space of infinite
dimension has rank `0`. This case needs no separate argument, because `Module.finrank` of a
tensor product of vector spaces is the product of the two `Module.finrank`s.

The injectivity of `TensorProduct.mapIncl` over a field is proved directly from the existence of
left inverses of injective linear maps, which avoids importing the theory of flat modules.
-/

public section

open Module LinearMap
open scoped Kronecker TensorProduct

namespace TensorProduct

section Field

variable {K V W V' W' : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

/-- Over a field, the dimension of the range of `TensorProduct.map f g` is the product of the
dimensions of the ranges of `f` and `g`. -/
theorem finrank_range_map (f : V →ₗ[K] V') (g : W →ₗ[K] W') :
    finrank K (range (map f g)) = finrank K (range f) * finrank K (range g) := by
  obtain ⟨u, hu⟩ := (range f).subtype.exists_leftInverse_of_injective (range f).ker_subtype
  obtain ⟨v, hv⟩ := (range g).subtype.exists_leftInverse_of_injective (range g).ker_subtype
  have hinj : Function.Injective (mapIncl (range f) (range g)) :=
    Function.LeftInverse.injective (g := map u v) fun x => by
      rw [mapIncl, ← LinearMap.comp_apply, ← map_comp, hu, hv, map_id, LinearMap.id_apply]
  rw [range_map, ← range_mapIncl, finrank_range_of_inj hinj, finrank_tensorProduct]

end Field

section Pi

variable (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]
variable (N : Type*) [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
variable (ι : Type*)

/-- For a free `R`-module `N` the natural map `N ⊗[R] (ι → R) → (ι → N)` is injective, for any
index type `ι`. For a finite `ι` it is the equivalence `TensorProduct.piScalarRight`. -/
theorem piScalarRightHom_injective [Module.Free R N] :
    Function.Injective (piScalarRightHom R S N ι) := by
  classical
  let b := Module.Free.chooseBasis R N
  have key (x : N ⊗[R] (ι → R)) (i : Module.Free.ChooseBasisIndex R N) (j : ι) :
      equivFinsuppOfBasisLeft b x i j = b.repr (piScalarRightHom R S N ι x j) i := by
    induction x with
    | tmul n f => simp [mul_comm]
    | add x y hx hy => simp [hx, hy]
  intro x y hxy
  apply (equivFinsuppOfBasisLeft b).injective
  ext i j
  rw [key, key, hxy]

end Pi

end TensorProduct

namespace Matrix

variable {K m n p q : Type*} [Field K]

/-- Over a field, the rank of the Kronecker product of two matrices is the product of their
ranks. The index types need not be finite. -/
theorem rank_kronecker (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨e, he, hcol⟩ : ∃ e : (p → K) ⊗[K] (m → K) →ₗ[K] m × p → K, Function.Injective e ∧
      ∀ j l, e (B.col l ⊗ₜ[K] A.col j) = (A ⊗ₖ B).col (j, l) := by
    refine ⟨(LinearEquiv.curry K K m p).symm.toLinearMap ∘ₗ
      TensorProduct.piScalarRightHom K K (p → K) m,
      (LinearEquiv.curry K K m p).symm.injective.comp
        (TensorProduct.piScalarRightHom_injective K K (p → K) m), fun j l => ?_⟩
    ext ⟨i, k⟩
    simp [Matrix.col, kroneckerMap_apply]
  have hrange : Submodule.span K (Set.range (A ⊗ₖ B).col) =
      (range (TensorProduct.map (Finsupp.linearCombination K B.col)
        (Finsupp.linearCombination K A.col))).map e := by
    rw [← LinearMap.range_comp, LinearMap.range_eq_map,
      ← ((Finsupp.basisSingleOne (R := K) (ι := q)).tensorProduct
        (Finsupp.basisSingleOne (R := K) (ι := n))).span_eq,
      Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨j, l⟩, rfl⟩
      exact ⟨(l, j), by simp [hcol]⟩
    · rintro ⟨⟨l, j⟩, rfl⟩
      exact ⟨(j, l), by simp [hcol]⟩
  rw [← finrank_span_range_col (A ⊗ₖ B), ← finrank_span_range_col A, ← finrank_span_range_col B,
    hrange, ← (Submodule.equivMapOfInjective e he _).finrank_eq,
    TensorProduct.finrank_range_map, Finsupp.range_linearCombination,
    Finsupp.range_linearCombination, mul_comm]

end Matrix
