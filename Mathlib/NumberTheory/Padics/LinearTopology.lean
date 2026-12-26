/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ValuativeRel
public import Mathlib.Topology.Algebra.ValuativeRel.LinearTopology

/-!
# Linear topologies on `ℚ_[p]` and `ℤ_[p]`

In this file, we show that the topologies on `ℚ_[p]` and `ℤ_[p]` are `ℤ_[p]`-linear, as an
application of the results in `Mathlib/Topology/Algebra/ValuativeRel/LinearTopology.lean`.

## Main statements

* `IsIntegerRing ℤ_[p]` : every element of `ℤ_[p]` has valuation at most one. Through
  `IsLinearTopology.of_isIntegerSMul`, this gives the instances `IsLinearTopology ℤ_[p] ℤ_[p]`
  and `IsLinearTopology ℤ_[p] ℚ_[p]`.

## Tags

p-adic, p adic, padic, valuation, linear topology, linearly topologized
-/

@[expose] public section

open ValuativeRel

variable {p : ℕ} [Fact p.Prime]

instance : IsIntegerRing ℤ_[p] :=
  isIntegerSMul_iff_forall_smul_one_vle_one.mpr fun x ↦ by
    rw [smul_eq_mul, mul_one,
      Valuation.vle_one_iff (Padic.mulValuation.comap (algebraMap ℤ_[p] ℚ_[p]))]
    exact Padic.mulValuation_le_one_iff_norm_le_one.mpr x.property
