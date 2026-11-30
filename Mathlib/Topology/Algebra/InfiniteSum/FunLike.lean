/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Hom.ContinuousEvalConst

/-! # Infinite sums and products of functions

We prove that for infinite sums `(∑' a, p a) m = ∑' a, p a m` provided that `p` is summable.
-/

public section

variable {ι α β F : Type*} [FunLike F α β] {p : ι → F} {q : F}
  [CommMonoid β] [TopologicalSpace β]
  [CommMonoid F] [TopologicalSpace F]
  [IsOneApply F] [IsMulApply F] [ContinuousEvalConst F α β]

@[to_additive]
theorem hasProd_eval (h : HasProd p q) (m : α) :
    HasProd (fun a => p a m) (q m) :=
  h.map (FunLike.evalMonoidHom _ m) (continuous_eval_const m)

@[to_additive]
theorem tprod_eval [T2Space β] (hp : Multipliable p) (m : α) : (∏' a, p a) m = ∏' a, p a m :=
  (hasProd_eval hp.hasProd m).tprod_eq.symm
