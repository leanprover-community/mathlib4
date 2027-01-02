/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Covering.LocalSections

/-!
# Poincaré lemma for 1-forms on simply connected sets

In this file we prove that a closed 1-form `ω` on an open simply connected set `U`
in a real or complex normed space `E`, with values in a Banach space `F`, is exact,
i.e., there exists a function `f : E → F`
such that `HasFDerivAt f (ω x) x` for all `x ∈ U`,
see `IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric`.
We can also prescribe the value of `f` at a point,
see `IsSimplyConnected.exists_eq_forall_hasFDerivAt_of_fderiv_symmetric`.

For the corollary about primitives of holomorphic functions on open simply connected domains in `ℂ`,
see `Mathlib/Analysis/Complex/Primitive.lean`.

## Generalizations

In fact, we prove a more general result,
see `exists_forall_eventuallyEq_nhdsWithin_comp_of_hasFDerivAt`.
It generalizes the theorem above in two directions.

- We allow `ω` to have a set `t` of singularities,
  as long as `ω` is locally exact on the set of nonsingular points.
  More precisely, we assume that small balls centered at points of `U`
  remain connected after removing `t`,
  and `ω` has a primitive on a punctured neighborhood `𝓝[tᶜ] x` of each `x ∈ U`, including `x ∈ t`.
  In this case, the conclusions hold away from `t`.
  The main use case is a primitive of a meromorphic function with zero residues.

- Instead of assuming that `U` is simply connected,
  we consider a continuous map `g : X → E` that takes values in `U`,
  where `X` is a simply connected locally path connected space.
  Then `ω` admits a primitive along `g`, i.e., a function `G : X → F`
  that locally has the form `f ∘ g`, where `f` is a local primitive of `ω`.
  The main use case is the projection `g` of the universal covering
  of a domain `U` that is not simply connected.

  We also provide versions of these theorems saying that
  `G x - G a - ω (g a) (g x - g a) = o(g x - g a)` as `x → a`,
  see `exists_forall_isLittleO_sub_of_hasFDerivAt`
  and `exists_forall_isLittleO_sub_of_fderiv_symmetric`.

The theorem about an open simply connected set corresponds to `t = ∅` and `g = id`
(formally, `g` is the inclusion of `U` into `E`).
We also provide versions that use only one of these two generalizations:

- `IsSimplyConnected.exists_forall_mem_diff_hasFDerivAt` deals with an open simply connected set `U`
  and a set `t` of singularities;
- `exists_forall_eventuallyEq_comp_of_fderiv_symmetric` deals with a map `g : X → E`
  and no singularities.

## Implementation details

The topological part of the proof is in `Mathlib/Topology/Covering/LocalSections.lean`.
Here we only verify the assumptions of the theorems proved in that file:
a primitive is locally unique up to a constant,
and Poincaré lemma for convex sets,
see `Mathlib/MeasureTheory/Integral/CurveIntegral/Poincare.lean`,
implies that `ω` has a primitive near each point of `U`.
-/

open Asymptotics Filter Function Metric Set
open scoped Topology

variable {𝕜 E F X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ω : E → E →L[𝕜] F} {U : Set E}

/-- If two functions have the same derivative near `x` and are equal at `x`,
then they are equal near `x`. -/
public theorem Filter.EventuallyEq.of_eventually_hasFDerivAt {f g : E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (ω y) y) (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (ω y) y)
    (hfg : f x = g x) : f =ᶠ[𝓝 x] g := by
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  rcases Metric.eventually_nhds_iff_ball.mp (hf.and hg) with ⟨ε, hε₀, hε⟩
  refine mem_of_superset (ball_mem_nhds x hε₀) ?_
  exact isOpen_ball.eqOn_of_fderiv_eq (𝕜 := 𝕜) (convex_ball x ε).isPreconnected
    (fun y hy ↦ (hε y hy).1.differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hε y hy).2.differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hε y hy).1.fderiv.trans (hε y hy).2.fderiv.symm) (mem_ball_self hε₀) hfg

/-- If `ball x r \ t` is connected for all sufficiently small `r > 0`,
then `x` has arbitrarily small open neighborhoods `W` such that `W \ t` is connected. -/
theorem exists_isOpen_isConnected_diff_of_ball {x : E} {t V : Set E}
    (hconn : ∀ᶠ r in 𝓝[>] 0, IsConnected (ball x r \ t)) (hV : V ∈ 𝓝 x) :
    ∃ W ⊆ V, IsOpen W ∧ x ∈ W ∧ IsConnected (W \ t) := by
  rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε₀, hε⟩
  rcases (hconn.and (Ioo_mem_nhdsGT hε₀)).exists with ⟨r, hr, hr₀, hrε⟩
  exact ⟨ball x r, (ball_subset_ball hrε.le).trans hε, isOpen_ball, mem_ball_self hr₀, hr⟩

/-- Let `ω` be a 1-form on an open simply connected set `U`,
possibly with a set `t` of singularities. Suppose that

- `U \ t` is an open set;
- for each `x ∈ U`, the set `ball x r \ t` is connected for all sufficiently small `r > 0`;
- for each `x ∈ U`, including `x ∈ t`, there exists a function that is a primitive of `ω`
  at all points of `tᶜ` near `x`.

Then `ω` has a primitive on `U \ t`.

For `t = ∅`, see `IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric`. -/
public theorem IsSimplyConnected.exists_forall_mem_diff_hasFDerivAt {t : Set E}
    (hUc : IsSimplyConnected U) (hUo : IsOpen U) (hUt : IsOpen (U \ t))
    (hconn : ∀ x ∈ U, ∀ᶠ r in 𝓝[>] 0, IsConnected (ball x r \ t))
    (hω : ∀ x ∈ U, ∃ f : E → F, ∀ᶠ y in 𝓝[tᶜ] x, HasFDerivAt f (ω y) y) :
    ∃ f : E → F, ∀ x ∈ U \ t, HasFDerivAt f (ω x) x := by
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  exact hUc.exists_forall_mem_diff_of_vadd (p := fun f x ↦ HasFDerivAt f (ω x) x)
    (fun _ _ _ hfg hf ↦ hfg.hasFDerivAt_iff.mp hf) (fun _ _ c hf ↦ hf.const_add c)
    (fun _ _ _ ↦ .of_eventually_hasFDerivAt) hUo hUt
    (fun x hx _ hV ↦ exists_isOpen_isConnected_diff_of_ball (hconn x hx) hV) hω

variable [TopologicalSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] {g : X → E}

/-- Let `ω` be a 1-form on an open set `U`, possibly with a set `t` of singularities. Suppose that

- `U \ t` is an open set;
- for each `x ∈ U`, the set `ball x r \ t` is connected for all sufficiently small `r > 0`;
- for each `x ∈ U`, including `x ∈ t`, there exists a function that is a primitive of `ω`
  at all points of `tᶜ` near `x`.

Let `g : X → E` be a continuous map from a simply connected locally path connected space
that takes values in `U`.
Then `ω` admits a primitive along `g` away from `t`, i.e., a function `G : X → F`
that locally has the form `f ∘ g` on `g ⁻¹' tᶜ`, where `f` is a local primitive of `ω` on `tᶜ`.

For `t = ∅`, see `exists_forall_eventuallyEq_comp_of_fderiv_symmetric`. -/
public theorem exists_forall_eventuallyEq_nhdsWithin_comp_of_hasFDerivAt {t : Set E}
    (hUo : IsOpen U) (hUt : IsOpen (U \ t))
    (hconn : ∀ x ∈ U, ∀ᶠ r in 𝓝[>] 0, IsConnected (ball x r \ t))
    (hω : ∀ x ∈ U, ∃ f : E → F, ∀ᶠ y in 𝓝[tᶜ] x, HasFDerivAt f (ω y) y)
    (hg : Continuous g) (hgU : ∀ x, g x ∈ U) :
    ∃ G : X → F, ∀ a, ∃ f : E → F,
      (∀ᶠ y in 𝓝[tᶜ] (g a), HasFDerivAt f (ω y) y) ∧ G =ᶠ[𝓝[g ⁻¹' tᶜ] a] f ∘ g := by
  exact exists_forall_exists_eventuallyEq_nhdsWithin_comp_of_vadd
    (p := fun f x ↦ HasFDerivAt f (ω x) x)
    (fun _ _ _ hfg hf ↦ hfg.hasFDerivAt_iff.mp hf) (fun _ _ c hf ↦ hf.const_add c)
    (fun _ _ _ ↦ .of_eventually_hasFDerivAt) hUo hUt
    (fun x hx _ hV ↦ exists_isOpen_isConnected_diff_of_ball (hconn x hx) hV) hω hg hgU

/-- Let `ω` be a 1-form on an open set `U`, possibly with a set `t` of singularities. Suppose that

- `U \ t` is an open set;
- for each `x ∈ U`, the set `ball x r \ t` is connected for all sufficiently small `r > 0`;
- for each `x ∈ U`, including `x ∈ t`, there exists a function that is a primitive of `ω`
  at all points of `tᶜ` near `x`.

Let `g : X → E` be a continuous map from a simply connected locally path connected space
that takes values in `U`.
Then `ω` admits a primitive along `g` away from `t`, i.e., a function `f : X → F` such that
`f x - f a - ω (g a) (g x - g a) = o(g x - g a)` as `x → a`, for all `a` such that `g a ∉ t`. -/
public theorem exists_forall_isLittleO_sub_of_hasFDerivAt {t : Set E}
    (hUo : IsOpen U) (hUt : IsOpen (U \ t))
    (hconn : ∀ x ∈ U, ∀ᶠ r in 𝓝[>] 0, IsConnected (ball x r \ t))
    (hω : ∀ x ∈ U, ∃ f : E → F, ∀ᶠ y in 𝓝[tᶜ] x, HasFDerivAt f (ω y) y)
    (hg : Continuous g) (hgU : ∀ x, g x ∈ U) :
    ∃ f : X → F, ∀ a, g a ∉ t →
      (fun x ↦ f x - f a - ω (g a) (g x - g a)) =o[𝓝 a] (g · - g a) := by
  rcases exists_forall_eventuallyEq_nhdsWithin_comp_of_hasFDerivAt hUo hUt hconn hω hg hgU
    with ⟨G, hG⟩
  refine ⟨G, fun a ha ↦ ?_⟩
  rcases hG a with ⟨f, hf, hGf⟩
  have ht : tᶜ ∈ 𝓝 (g a) := mem_of_superset (hUt.mem_nhds ⟨hgU a, ha⟩) fun _ ↦ And.right
  rw [nhdsWithin_eq_nhds.mpr ht] at hf
  rw [nhdsWithin_eq_nhds.mpr (hg.continuousAt ht)] at hGf
  refine EventuallyEq.trans_isLittleO ?_ (hf.self_of_nhds.isLittleO.comp_tendsto hg.continuousAt)
  filter_upwards [hGf] with x hx
  simp [hx, hGf.self_of_nhds]

section Closed

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F]

/-- A closed 1-form on an open set has a primitive near each point of this set. -/
public theorem IsOpen.exists_eventually_hasFDerivAt_of_fderiv_symmetric (hUo : IsOpen U)
    (hωd : DifferentiableOn ℝ ω U)
    (hω_symm : ∀ x ∈ U, ∀ y z, fderiv ℝ ω x y z = fderiv ℝ ω x z y) {x : E} (hx : x ∈ U) :
    ∃ f : E → F, ∀ᶠ y in 𝓝 x, HasFDerivAt f (ω y) y := by
  rcases Metric.isOpen_iff.mp hUo x hx with ⟨ε, hε₀, hε⟩
  rcases (convex_ball x ε).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    (hωd.mono hε) (fun y hy ↦ hω_symm y (hε hy)) with ⟨f, hf⟩
  exact ⟨f, mem_of_superset (ball_mem_nhds x hε₀) hf⟩

/-- **Poincaré lemma** for 1-forms on open simply connected sets:
if `ω` is a closed 1-form on an open simply connected set `U`, then it has a primitive on `U`.

See also `IsSimplyConnected.exists_forall_mem_diff_hasFDerivAt` for a version
that allows singularities, `exists_forall_eventuallyEq_comp_of_fderiv_symmetric`
for a version about primitives along a map from a simply connected space,
and `exists_forall_eventuallyEq_nhdsWithin_comp_of_hasFDerivAt` for a common generalization. -/
public theorem IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric
    (hUc : IsSimplyConnected U) (hUo : IsOpen U) (hωd : DifferentiableOn ℝ ω U)
    (hω_symm : ∀ x ∈ U, ∀ y z, fderiv ℝ ω x y z = fderiv ℝ ω x z y) :
    ∃ f : E → F, ∀ x ∈ U, HasFDerivAt f (ω x) x :=
  hUc.exists_forall_mem_of_vadd (p := fun f x ↦ HasFDerivAt f (ω x) x)
    (fun _ _ _ hfg hf ↦ hfg.hasFDerivAt_iff.mp hf) (fun _ _ c hf ↦ hf.const_add c)
    (fun _ _ _ ↦ .of_eventually_hasFDerivAt) hUo
    fun _ hx ↦ hUo.exists_eventually_hasFDerivAt_of_fderiv_symmetric hωd hω_symm hx

/-- **Poincaré lemma** for 1-forms on open simply connected sets:
if `ω` is a closed 1-form on an open simply connected set `U`,
then it has a primitive on `U` that takes a given value `y₀` at a given point `x₀`.

See also `IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric`
for a version without the condition `f x₀ = y₀`. -/
public theorem IsSimplyConnected.exists_eq_forall_hasFDerivAt_of_fderiv_symmetric
    (hUc : IsSimplyConnected U) (hUo : IsOpen U) (hωd : DifferentiableOn ℝ ω U)
    (hω_symm : ∀ x ∈ U, ∀ y z, fderiv ℝ ω x y z = fderiv ℝ ω x z y) (x₀ : E) (y₀ : F) :
    ∃ f : E → F, f x₀ = y₀ ∧ ∀ x ∈ U, HasFDerivAt f (ω x) x := by
  rcases hUc.exists_forall_hasFDerivAt_of_fderiv_symmetric hUo hωd hω_symm with ⟨f, hf⟩
  exact ⟨fun x ↦ f x - f x₀ + y₀, by simp, fun x hx ↦ ((hf x hx).sub_const _).add_const _⟩

/-- Let `ω` be a closed 1-form on an open set `U`.
Let `g : X → E` be a continuous map from a simply connected locally path connected space
that takes values in `U`.
Then `ω` admits a primitive along `g`, i.e., a function `G : X → F`
that locally has the form `f ∘ g`, where `f` is a local primitive of `ω`. -/
public theorem exists_forall_eventuallyEq_comp_of_fderiv_symmetric (hUo : IsOpen U)
    (hωd : DifferentiableOn ℝ ω U)
    (hω_symm : ∀ x ∈ U, ∀ y z, fderiv ℝ ω x y z = fderiv ℝ ω x z y)
    (hg : Continuous g) (hgU : ∀ x, g x ∈ U) :
    ∃ G : X → F, ∀ a, ∃ f : E → F,
      (∀ᶠ y in 𝓝 (g a), HasFDerivAt f (ω y) y) ∧ G =ᶠ[𝓝 a] f ∘ g := by
  simpa using exists_forall_eventuallyEq_nhdsWithin_comp_of_hasFDerivAt (t := ∅) hUo
    (by simpa using hUo)
    (fun x _ ↦ by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (convex_ball x r).isConnected (nonempty_ball.mpr hr))
    (fun x hx ↦ by
      simpa using hUo.exists_eventually_hasFDerivAt_of_fderiv_symmetric hωd hω_symm hx) hg hgU

/-- Let `ω` be a closed 1-form on an open set `U`.
Let `g : X → E` be a continuous map from a simply connected locally path connected space
that takes values in `U`.
Then `ω` admits a primitive along `g`, i.e., a function `f : X → F` such that
`f x - f a - ω (g a) (g x - g a) = o(g x - g a)` as `x → a`, for all `a`. -/
public theorem exists_forall_isLittleO_sub_of_fderiv_symmetric (hUo : IsOpen U)
    (hωd : DifferentiableOn ℝ ω U)
    (hω_symm : ∀ x ∈ U, ∀ y z, fderiv ℝ ω x y z = fderiv ℝ ω x z y)
    (hg : Continuous g) (hgU : ∀ x, g x ∈ U) :
    ∃ f : X → F, ∀ a, (fun x ↦ f x - f a - ω (g a) (g x - g a)) =o[𝓝 a] (g · - g a) := by
  simpa only [mem_empty_iff_false, not_false_eq_true, forall_const] using
    exists_forall_isLittleO_sub_of_hasFDerivAt (t := ∅) hUo (by simpa using hUo)
    (fun x _ ↦ by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simpa using (convex_ball x r).isConnected (nonempty_ball.mpr hr))
    (fun x hx ↦ by
      simpa using hUo.exists_eventually_hasFDerivAt_of_fderiv_symmetric hωd hω_symm hx) hg hgU

end Closed
