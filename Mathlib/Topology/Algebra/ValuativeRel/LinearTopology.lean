/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.RingTheory.Valuation.ValuativeRel.Integers
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology

/-!
# Linearity of valuative topologies

In this file, we show that the topology on a ring `R` carrying a valuative topology is linear over
any ring `O` acting on `R` without increasing the valuation.

## Main statements

* `IsLinearTopology.of_isIntegerSMul` : if `[IsIntegerSMul O R]`, then the topology on `R` is
  `O`-linear.
* `Valuation.IsIntegers.isLinearTopology` : if `O` is a ring of integers of `valuation R` in the
  sense of `Valuation.IsIntegers`, then the topology on `R` is `O`-linear.
-/

public section

open ValuativeRel

variable {O R : Type*} [Ring O] [Ring R] [Module O R]
  [ValuativeRel R] [TopologicalSpace R] [IsValuativeTopology R]

namespace IsLinearTopology

section SMul

theorem of_valuation_smul_le
    (h : ∀ (o : O) (x : R), valuation R (o • x) ≤ valuation R x) : IsLinearTopology O R :=
  IsLinearTopology.mk_of_hasBasis O (p := fun _ : (ValueGroupWithZero R)ˣ ↦ True)
    (s := (valuation R).ltSubmoduleOfSMulLe h) (IsValuativeTopology.hasBasis_nhds_zero R)

instance of_isIntegerSMul [IsIntegerSMul O R] : IsLinearTopology O R :=
  .of_valuation_smul_le valuation_smul_le

instance : IsLinearTopology (valuation R).integer (valuation R).integer :=
  Topology.IsInducing.subtypeVal.isLinearTopology
    (⟨(valuation R).integer.subtype, fun _ _ ↦ rfl⟩ : (valuation R).integer →ₗ[_] R)

end SMul

end IsLinearTopology

section IsIntegers

variable {A : Type*} [CommRing A] [ValuativeRel A] {O : Type*} [CommRing O] [Algebra O A]
  [TopologicalSpace A] [IsValuativeTopology A]

theorem _root_.Valuation.IsIntegers.isLinearTopology {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation A Γ₀} [v.Compatible]
    (hO : v.IsIntegers O) : IsLinearTopology O A :=
  have := hO.of_compatible.isIntegerSMul
  .of_isIntegerSMul

end IsIntegers
