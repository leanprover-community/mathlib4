/-
Copyright (c) 2025 Nikolas Tapia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.RingTheory.Bialgebra.Primitive

/-!
# Bialgebra structure on `FreeAlgebra R X`

In this file we define the natural bialgebra structure on `FreeAlgebra R X`.
The comultiplication is the unique algebra homomorphism satisfying
`comul (ι R x) = ι R x ⊗ₜ 1 + 1 ⊗ₜ ι R x` for all `x : X`, and the counit is `algebraMapInv`.
-/

public section

namespace FreeAlgebra

open TensorProduct

variable {R X : Type*} [CommSemiring R]

instance instBialgebra : Bialgebra R (FreeAlgebra R X) := .ofAlgHom
  (lift R fun x ↦ ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x)
  algebraMapInv
  (by ext; simp [tmul_add, add_tmul, Algebra.TensorProduct.one_def, add_assoc])
  (by ext; simp)
  (by ext; simp)

@[simp]
lemma comul_ι (x : X) : Coalgebra.comul (ι R x) = ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x :=
  lift_ι_apply _ x

@[simp]
lemma counit_ι (x : X) : Coalgebra.counit (R := R) (ι R x) = 0 :=
  algebraMapInv_ι x

/-- The generators of the free algebra are primitive. -/
lemma isPrimitiveElem_ι (x : X) : Bialgebra.IsPrimitiveElem R (ι R x) where
  counit_eq_zero := counit_ι x
  comul_eq_tmul_add_tmul := by rw [comul_ι, add_comm]

instance instIsCocomm : Coalgebra.IsCocomm R (FreeAlgebra R X) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (FreeAlgebra R X) (FreeAlgebra R X)).toAlgHom.comp
        (Bialgebra.comulAlgHom R _) = Bialgebra.comulAlgHom R (FreeAlgebra R X) := by
      ext; simp [add_comm]
    congrm ($h).toLinearMap

end FreeAlgebra
