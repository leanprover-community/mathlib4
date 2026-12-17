/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ValuativeRel
public import Mathlib.Topology.Algebra.ValuativeRel.LinearTopology

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Linear topologies on `ℚ_[p]` and `ℤ_[p]`

In this file, we show that the topologies on `ℚ_[p]` and `ℤ_[p]` are `ℤ_[p]`-linear, as an
application of the results in `Mathlib/Topology/Algebra/ValuativeRel/LinearTopology.lean`.

## Main statements

* `IsLinearTopology ℤ_[p] ℤ_[p]` : the topology on `ℤ_[p]` is `ℤ_[p]`-linear, i.e. `ℤ_[p]` is a
  linearly topologized ring.
* `IsLinearTopology ℤ_[p] ℚ_[p]` : the topology on `ℚ_[p]` is `ℤ_[p]`-linear.

## Tags

p-adic, p adic, padic, valuation, linear topology, linearly topologized
-/

@[expose] public section

open ValuativeRel

variable {p : ℕ} [Fact p.Prime]

instance : IsIntegerRing ℤ_[p] :=
  .of_forall_smul_one_vle_one fun x ↦ by
    rw [smul_eq_mul, mul_one,
      Valuation.vle_one_iff (Padic.mulValuation.comap (algebraMap ℤ_[p] ℚ_[p]))]
    exact Padic.mulValuation_le_one_iff_norm_le_one.mpr x.property

-- These instances can be inferred, but are kept around as useful shortcuts.
instance : IsLinearTopology ℤ_[p] ℤ_[p] := inferInstance

instance : IsLinearTopology ℤ_[p] ℚ_[p] := inferInstance
