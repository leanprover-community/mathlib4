/-
Copyright (c) 2026 Wronskian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wronskian
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Interior product on the exterior algebra

`ExteriorAlgebra R M` is defined as `CliffordAlgebra 0`, and
`CliffordAlgebra.contractLeft` is the interior product.  This file
exposes the operation in the `ExteriorAlgebra` namespace.

## Main definitions

- `ExteriorAlgebra.contractLeft`: interior product by a covector.

## Main results

- `ExteriorAlgebra.contractLeft_ι`: value on a generator.
- `ExteriorAlgebra.contractLeft_ι_mul`: the super-Leibniz rule.
- `ExteriorAlgebra.contractLeft_contractLeft`: contraction squares to
  zero.
-/

namespace ExteriorAlgebra

public section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The interior product `ι_d` on the exterior algebra, for a covector
`d : Module.Dual R M`. -/
def contractLeft :
    Module.Dual R M →ₗ[R] ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M))

@[simp]
theorem contractLeft_ι (d : Module.Dual R M) (m : M) :
    contractLeft d (ι R m) = algebraMap R _ (d m) :=
  CliffordAlgebra.contractLeft_ι (Q := (0 : QuadraticForm R M)) d m

@[simp]
theorem contractLeft_algebraMap (d : Module.Dual R M) (r : R) :
    contractLeft d (algebraMap R _ r) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap (Q := (0 : QuadraticForm R M)) d r

@[simp]
theorem contractLeft_one (d : Module.Dual R M) : contractLeft d 1 = 0 :=
  CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm R M)) d

/-- The super-Leibniz rule on a left generator. -/
theorem contractLeft_ι_mul (d : Module.Dual R M) (a : M) (b : ExteriorAlgebra R M) :
    contractLeft d (ι R a * b) = d a • b - ι R a * contractLeft d b :=
  CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm R M)) d a b

/-- Contraction squares to zero. -/
theorem contractLeft_contractLeft (d : Module.Dual R M) (x : ExteriorAlgebra R M) :
    contractLeft d (contractLeft d x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft (Q := (0 : QuadraticForm R M)) d x

/-- Two contractions anticommute. -/
theorem contractLeft_comm (d d' : Module.Dual R M) (x : ExteriorAlgebra R M) :
    contractLeft d (contractLeft d' x) =
      -contractLeft d' (contractLeft d x) :=
  CliffordAlgebra.contractLeft_comm (Q := (0 : QuadraticForm R M)) d d' x

end

end ExteriorAlgebra
