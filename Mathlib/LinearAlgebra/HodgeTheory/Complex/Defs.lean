/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.Complex.Model
public import Mathlib.LinearAlgebra.HodgeTheory.Filtration.Basic
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Defs

/-!
# Layer 1a: complex mixed Hodge structures with explicit opposite filtration

This file defines `IsComplexMixedHodge`, the layer-1a typeclass for complex mixed Hodge
structures with an **explicit** opposite filtration `F'' : ℤ → Submodule ℂ VC`.

## Main definitions

* `IsComplexMixedHodge K V VC F''` : a `K`-vector space `V` with complex model `VC`,
  weight filtration on `V`, Hodge filtration on `VC`, and an explicit opposite filtration
  `F'' : ℤ → Submodule ℂ VC`, such that the triple `(weightC, F, F'')` is a
  `IsMixedHodgeTriple`.
-/

@[expose] public section

/-- A **complex mixed Hodge structure** with `K`-form: a `K`-vector space `V` with complex
model `VC`, together with weight filtration on `V`, Hodge filtration on `VC`, and an explicit
opposite filtration `F'' : ℤ → Submodule ℂ VC` such that the triple `(weightC, F, F'')` is
a `IsMixedHodgeTriple`. -/
class IsComplexMixedHodge (K V VC : Type*)
    [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [ComplexModel K V VC] [WeightFiltration K V] [HodgeFiltration VC]
    (F'' : ℤ → Submodule ℂ VC) : Prop where
  /-- The triple `(weightC, F, F'')` satisfies the mixed Hodge structure axioms. -/
  triple : IsMixedHodgeTriple
      (ComplexModel.weightC (K := K) (V := V) (VC := VC))
      (HodgeFiltration.F (VC := VC))
      F''

end
