/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.Coalgebra.Convolution

import Mathlib.Algebra.Ring.GeomSum

/-!
# Pointwise nilpotent elements of the convolution algebra

Let `C` be a coalgebra and `A` an algebra. A linear map `f : C →ₗ[R] A` is pointwise nilpotent
for the convolution product if for each `x` the convolution powers `(f ^ k) x` eventually vanish.
Then `1 - f` is invertible in the convolution algebra, with inverse the geometric series
`∑ k, f ^ k`.

## References

* {cite "GrinbergReiner2020"}[D. Grinberg, V. Reiner, _Hopf algebras in combinatorics_],
  Definition 1.7.10 (pointwise `⋆`-nilpotent maps).
-/

public section

open Coalgebra WithConv

namespace LinearMap

variable {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Ring A] [Algebra R A] {f : WithConv (C →ₗ[R] A)}

/-- A linear map `f` from a coalgebra to an algebra is pointwise nilpotent for the convolution
product if for each `x` the convolution powers `(f ^ k) x` eventually vanish. -/
@[expose] def IsPointwiseConvNilpotent (f : WithConv (C →ₗ[R] A)) : Prop :=
  ∀ x, ∃ N, ∀ k, N ≤ k → (f ^ k) x = 0

namespace IsPointwiseConvNilpotent

variable (hf : IsPointwiseConvNilpotent f)

include hf in
theorem hasFiniteSupport (x : C) : (fun k ↦ (f ^ k) x).HasFiniteSupport :=
  let ⟨N, hN⟩ := hf x
  (Set.finite_lt_nat N).subset fun k hk ↦ not_le.1 fun h ↦ hk (hN k h)

/-- The geometric series `∑ k, f ^ k` in the convolution algebra, for `f` pointwise nilpotent. -/
noncomputable def geomSeries : WithConv (C →ₗ[R] A) :=
  toConv
    { toFun x := ∑ᶠ k, (f ^ k) x
      map_add' x y := by
        simp only [map_add, finsum_add_distrib (hf.hasFiniteSupport x) (hf.hasFiniteSupport y)]
      map_smul' r x := by
        simp only [map_smul, RingHom.id_apply, smul_finsum' r (hf.hasFiniteSupport x)] }

/-- On a finite set, the geometric series is a finite geometric sum. -/
theorem exists_geomSeries_apply_eq (s : Finset C) :
    ∃ N, ∀ x ∈ s, (f ^ N) x = 0 ∧ hf.geomSeries x = (∑ k ∈ Finset.range N, f ^ k) x := by
  choose N hN using fun x ↦ hf x
  refine ⟨s.sup N, fun x hx ↦ ⟨hN x _ (Finset.le_sup hx), ?_⟩⟩
  have : (Function.support fun k ↦ (f ^ k) x) ⊆ Finset.range (s.sup N) := fun k hk ↦ by
    simpa using fun h ↦ hk (hN x k ((Finset.le_sup hx).trans h))
  simpa [geomSeries] using finsum_eq_sum_of_support_subset _ this

theorem geomSeries_mul_one_sub : hf.geomSeries * (1 - f) = 1 := by
  classical
  ext x
  let 𝓡 := ℛ R x
  obtain ⟨N, hN⟩ := hf.exists_geomSeries_apply_eq (insert x (𝓡.index.image 𝓡.left))
  rw [𝓡.convMul_apply, Finset.sum_congr rfl fun i hi ↦ by
    rw [(hN _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))).2],
    ← 𝓡.convMul_apply, geom_sum_mul_neg]
  simp [(hN x (Finset.mem_insert_self ..)).1]

theorem one_sub_mul_geomSeries : (1 - f) * hf.geomSeries = 1 := by
  classical
  ext x
  let 𝓡 := ℛ R x
  obtain ⟨N, hN⟩ := hf.exists_geomSeries_apply_eq (insert x (𝓡.index.image 𝓡.right))
  rw [𝓡.convMul_apply, Finset.sum_congr rfl fun i hi ↦ by
    rw [(hN _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))).2],
    ← 𝓡.convMul_apply, mul_neg_geom_sum]
  simp [(hN x (Finset.mem_insert_self ..)).1]

include hf in
theorem isUnit_one_sub : IsUnit (1 - f) :=
  ⟨⟨1 - f, hf.geomSeries, hf.one_sub_mul_geomSeries, hf.geomSeries_mul_one_sub⟩, rfl⟩

end IsPointwiseConvNilpotent

end LinearMap
