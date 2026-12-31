/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.RingTheory.Coalgebra.Graded
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Connected graded bialgebras are Hopf algebras

Let `𝒜 : ℕ → Submodule R A` grade the comultiplication of a bialgebra `A` and span `A`. If `𝒜 0`
consists of scalar multiples of `1`, then `A` admits an antipode, given by Takeuchi's formula:
`uε - id` is pointwise nilpotent for the convolution product, so `id = uε - (uε - id)` is inverted
by the geometric series `∑ k, (uε - id) ^ k`.

## Main declarations

* `HopfAlgebra.ofGradedConnected`: a connected graded bialgebra is a Hopf algebra.

## TODO

* Show that the antipode of `HopfAlgebra.ofGradedConnected` is a graded map.

## References

* {cite "GrinbergReiner2020"}[D. Grinberg, V. Reiner, _Hopf algebras in combinatorics_],
  Proposition 1.4.16 (existence) and Proposition 1.4.24 (Takeuchi's formula).
-/

public section

open Coalgebra WithConv

namespace HopfAlgebra

open LinearMap

variable {R A : Type*} [CommSemiring R] [Ring A] [Bialgebra R A]
  (𝒜 : ℕ → Submodule R A) [SetLike.GradedComul 𝒜] (htop : ⨆ n, 𝒜 n = ⊤) (hzero : 𝒜 0 ≤ 1)
include htop hzero

/-- In a connected graded bialgebra, `uε - id` is pointwise nilpotent for the convolution
product. -/
theorem isPointwiseConvNilpotent_one_sub_id :
    IsPointwiseConvNilpotent (1 - toConv .id : WithConv (A →ₗ[R] A)) :=
  isPointwiseConvNilpotent_of_forall_mem_zero 𝒜 htop fun a ha ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (hzero ha)
    simp

/-- A connected graded bialgebra is a Hopf algebra, with antipode given by Takeuchi's formula
`∑ k, (uε - id) ^ k`.

See {library_note}`reducible non-instances`. -/
noncomputable abbrev ofGradedConnected : HopfAlgebra R A :=
  have h := isPointwiseConvNilpotent_one_sub_id 𝒜 htop hzero
  ofConvInverse h.geomSeries.ofConv (by simpa using h.geomSeries_mul_one_sub)
    (by simpa using h.one_sub_mul_geomSeries)

end HopfAlgebra
