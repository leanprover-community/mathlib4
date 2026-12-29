/-
Copyright (c) 2026 Miguel Torres Pérez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel Torres Pérez
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Rank of a Kronecker product

This file shows that, over a field, the rank of the Kronecker product of two matrices is the
product of their ranks.

## Main results

* `TensorProduct.finrank_range_map`: over a field, the range of `TensorProduct.map f g` has
  dimension `finrank (range f) * finrank (range g)`.
* `Matrix.rank_kronecker`: over a field, `(A ⊗ₖ B).rank = A.rank * B.rank`.

## Implementation notes

The matrix statement is deduced from the statement about linear maps via
`Matrix.toLin_kronecker`. The injectivity of `TensorProduct.mapIncl` over a field is proved
directly from the existence of left inverses of injective linear maps, which avoids importing
the theory of flat modules.
-/

public section

open Module LinearMap
open scoped Kronecker

namespace TensorProduct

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

end TensorProduct

namespace Matrix

variable {K m n p q : Type*} [Field K] [Finite m] [Finite n] [Finite p] [Finite q]

/-- Over a field, the rank of the Kronecker product of two matrices is the product of their
ranks. -/
theorem rank_kronecker (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  cases nonempty_fintype n
  cases nonempty_fintype q
  rw [rank_eq_finrank_range_toLin (A ⊗ₖ B) ((Pi.basisFun K m).tensorProduct (Pi.basisFun K p))
      ((Pi.basisFun K n).tensorProduct (Pi.basisFun K q)),
    rank_eq_finrank_range_toLin A (Pi.basisFun K m) (Pi.basisFun K n),
    rank_eq_finrank_range_toLin B (Pi.basisFun K p) (Pi.basisFun K q), toLin_kronecker,
    TensorProduct.finrank_range_map]

end Matrix
