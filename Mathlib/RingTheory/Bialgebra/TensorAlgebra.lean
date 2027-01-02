/-
Copyright (c) 2025 Nikolas Tapia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module

public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.RingTheory.Bialgebra.Primitive

/-!
# Bialgebra structure on `TensorAlgebra R M`

In this file we define the natural bialgebra structure on `TensorAlgebra R M`.
The comultiplication is the unique algebra homomorphism satisfying
`comul (ι R m) = ι R m ⊗ₜ 1 + 1 ⊗ₜ ι R m` for all `m : M`, and the counit is `algebraMapInv`.
-/

public section

namespace TensorAlgebra

open TensorProduct

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

instance instBialgebra : Bialgebra R (TensorAlgebra R M) := .ofAlgHom
  (lift R <| (TensorProduct.mk R _ _).flip 1 ∘ₗ ι R + TensorProduct.mk R _ _ 1 ∘ₗ ι R)
  algebraMapInv
  (by ext; simp [tmul_add, add_tmul, Algebra.TensorProduct.one_def, add_assoc])
  (by ext; simp)
  (by ext; simp)

@[simp]
lemma comul_ι (m : M) : Coalgebra.comul (ι R m) = ι R m ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R m :=
  lift_ι_apply _ m

@[simp]
lemma counit_ι (m : M) : Coalgebra.counit (R := R) (ι R m) = 0 :=
  algebraMapInv_ι m

/-- The generators of the tensor algebra are primitive. -/
lemma isPrimitiveElem_ι (m : M) : Bialgebra.IsPrimitiveElem R (ι R m) where
  counit_eq_zero := counit_ι m
  comul_eq_tmul_add_tmul := by rw [comul_ι, add_comm]

instance instIsCocomm : Coalgebra.IsCocomm R (TensorAlgebra R M) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (TensorAlgebra R M) (TensorAlgebra R M)).toAlgHom.comp
        (Bialgebra.comulAlgHom R _) = Bialgebra.comulAlgHom R (TensorAlgebra R M) := by
      ext; simp [add_comm]
    congrm ($h).toLinearMap

end TensorAlgebra
