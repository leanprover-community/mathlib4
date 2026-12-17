/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Linearity of valuative topologies

In this file, we show that the topology on a ring `R` carrying a valuative topology is linear over
any ring `O` acting on `R` without increasing the valuation.

## Main statements

* `IsLinearTopology.of_isIntegerSMul` : if `[IsIntegerSMul O R]`, then the topology on `R` is
  `O`-linear.
* `Valuation.Integers.isLinearTopology` : if `O` is a ring of integers of `valuation R` in the sense
  of `Valuation.Integers`, then the topology on `R` is `O`-linear.
-/

@[expose] public section

open ValuativeRel

variable {O R : Type*} [Ring O] [Ring R] [Module O R]
  [ValuativeRel R] [TopologicalSpace R] [IsValuativeTopology R]

namespace IsLinearTopology

section SMul

theorem of_valuation_smul_le
    (h : ∀ (o : O) (x : R), valuation R (o • x) ≤ valuation R x) : IsLinearTopology O R :=
  IsLinearTopology.mk_of_hasBasis O (p := fun _ : (ValueGroupWithZero R)ˣ ↦ True)
    (s := (valuation R).ltSubmoduleOfSMulLe h) (IsValuativeTopology.hasBasis_nhds_zero R)

theorem of_valuation_smul_le_of_isInducing [TopologicalSpace O]
    (h : ∀ (o : O) (x : R), valuation R (o • x) ≤ valuation R x)
    (f : O →ₗ[O] R) (hf : Topology.IsInducing f) : IsLinearTopology O O := by
  refine IsLinearTopology.mk_of_hasBasis O (p := fun _ : (ValueGroupWithZero R)ˣ ↦ True)
    (s := fun γ ↦ ((valuation R).ltSubmoduleOfSMulLe h γ).comap f) ?_
  rw [hf.nhds_eq_comap, map_zero]
  exact (IsValuativeTopology.hasBasis_nhds_zero R).comap _

instance of_isIntegerSMul [IsIntegerSMul O R] : IsLinearTopology O R :=
  .of_valuation_smul_le fun o x ↦ valuation_smul_le o x

theorem of_isIntegerSMul_of_isInducing [IsIntegerSMul O R]
    [TopologicalSpace O] (f : O →ₗ[O] R) (hf : Topology.IsInducing f) : IsLinearTopology O O :=
  .of_valuation_smul_le_of_isInducing (fun o x ↦ valuation_smul_le o x) f hf

end SMul

end IsLinearTopology

section Integers

variable {A : Type*} [CommRing A] [ValuativeRel A] {O : Type*} [CommRing O] [Algebra O A]
  [TopologicalSpace A] [IsValuativeTopology A]

theorem _root_.Valuation.Integers.isLinearTopology (hO : (valuation A).Integers O) :
    IsLinearTopology O A :=
  have := hO.isIntegerSMul
  .of_isIntegerSMul

theorem _root_.Valuation.Integers.isLinearTopology_self [TopologicalSpace O]
    (hO : (valuation A).Integers O) (hf : Topology.IsInducing (algebraMap O A)) :
    IsLinearTopology O O :=
  have := hO.isIntegerSMul
  .of_isIntegerSMul_of_isInducing (Algebra.linearMap O A) hf

end Integers
