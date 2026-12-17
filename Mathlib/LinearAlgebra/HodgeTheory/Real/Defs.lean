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
# Layer 1b: real mixed Hodge structures

This file defines `IsMixedHodge`, the layer-1b typeclass for **real mixed Hodge structures**
(over a real field `K`).  The opposite filtration `F''` is derived from the Hodge filtration
via complex conjugation, and is not an explicit parameter.

## Main definitions

* `IsMixedHodge K V VC` : a `K`-vector space `V` with complexification `VC`, weight filtration
  on `V`, and Hodge filtration on `VC`, such that the triple `(weightC, F, conjF)` is a
  `IsMixedHodgeTriple`.  Here `conjF p = conj '' (F p)` is the conjugate Hodge filtration
  derived from the `Complexification` structure.
-/

@[expose] public section

/-- A **real mixed Hodge structure** (over a real field `K`): a `K`-vector space `V` with
complexification `VC`, weight filtration on `V`, and Hodge filtration on `VC`, such that
the triple `(weightC, F, conjF)` is a `IsMixedHodgeTriple`.

The opposite filtration is `conjF p = conj '' (F p)`, where `conj` is the complex conjugation
on `VC` coming from the `Complexification` instance. -/
class IsMixedHodge (K V VC : Type*)
    [Field K] [Algebra K ℝ] [IsScalarTower K ℝ ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [inst : Complexification K V VC] [WeightFiltration K V] [HodgeFiltration VC] : Prop where
  /-- The triple `(weightC, F, conjF)` satisfies the mixed Hodge structure axioms. -/
  triple : IsMixedHodgeTriple
      (ComplexModel.weightC (K := K) (V := V) (VC := VC))
      (HodgeFiltration.F (VC := VC))
      (Complexification.conjF (inst := inst))

end
