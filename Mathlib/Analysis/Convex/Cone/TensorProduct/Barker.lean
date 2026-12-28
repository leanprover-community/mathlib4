/-
Copyright (c) 2026 Bjørn Solheim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Solheim
-/
module

public import Mathlib.Analysis.Convex.Cone.TensorProduct

import Mathlib.Analysis.Convex.AffineDiameter
import Mathlib.Analysis.Convex.Asplund
import Mathlib.Analysis.Convex.Cone.Base
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Straszewicz

/-!
# Barker's conjecture on tensor products of cones

The minimal and maximal tensor products of two closed, salient cones in finite-dimensional real
spaces agree if and only if one of the cones is simplicial. This was conjectured by Barker and
proved by Aubrun, Lami, Palazuelos and Plávala
{cite "aubrunEntangleabilityCones2021"}[Aubrun et al. 2021] for cones that span the space. The
general case follows by passing to the linear spans of the cones. A cone is salient (`IsPointed`)
if it contains no line.

If one of the cones is simplicial, equality is
`PointedCone.minTensorProduct_eq_max_iff_of_simplicial_left` or its right-hand counterpart. The
converse has two steps, as in {cite "aubrunEntangleabilityCones2021"}[Aubrun et al. 2021].

* Let `C` be a closed, salient cone that is not simplicial and spans the space. Then there is a
  linear map `x ↦ (e x, u x, v x)` that sends the nonzero elements of `C` into a cone `T` over a
  square. Their images avoid the extreme rays of `T`. There is also a parallelogram in `C` whose
  vertices are each sent into a separate facet of the cone `T`
  (`PointedCone.IsInscribedParallelogram`). The map and the parallelogram are obtained from an
  exposed ray of `C`, an exposed face of `C` and an affine diameter of the image of a base of `C` in
  a quotient space.
* From such data for two (non-simplicial) cones `C` and `D` we construct a nonzero element `z` of
  the maximal tensor product and a functional `W` that is positive on the nonzero elements of the
  minimal tensor product. Specifically we can write `W z = (u b - v a) * (u' b' - v' a')`. Here `a`,
  `b` and `a'`, `b'` are the half-diagonals of the parallelograms. If the minimal and maximal tensor
  products agree, this product is positive. But interchanging `u` with `v` and `a` with `b` gives
  data of the same kind for `C`, and changes the sign of the product, and hence by contradiction the
  tensor products must differ.

## Main results

* `ProperCone.minTensorProduct_eq_max_iff`: Barker's conjecture.

## References

* {cite "aubrunEntangleabilityCones2021"}[Aubrun et al. _Entangleability of cones_]
-/

open Set TensorProduct
open scoped Pointwise Topology

namespace PointedCone

section Algebra

variable {𝕜 E F : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- A bound for the bilinear form `x₁ * (y₁ + y₂) + x₂ * (y₁ - y₂)` on a product of two squares.
This is a form of the CHSH inequality. -/
private theorem abs_mul_add_add_mul_sub_le {x x₁ x₂ y y₁ y₂ : 𝕜} (hx₁ : |x₁| ≤ x) (hx₂ : |x₂| ≤ x)
    (hy₁ : |y₁| ≤ y) (hy₂ : |y₂| ≤ y) :
    |x₁ * (y₁ + y₂) + x₂ * (y₁ - y₂)| ≤ 2 * (x * y) := by
  have hx : 0 ≤ x := (abs_nonneg x₁).trans hx₁
  have hy : |y₁ + y₂| + |y₁ - y₂| ≤ 2 * y := by grind
  grw [abs_add_le, abs_mul, abs_mul, hx₁, hx₂, ← mul_add, hy, mul_left_comm]

/-- The inequality of `abs_mul_add_add_mul_sub_le` is strict if `(x₁, x₂)` is not a vertex of the
square `[-x, x] × [-x, x]` and `(y₁, y₂)` is not a vertex of the square `[-y, y] × [-y, y]`. -/
private theorem abs_mul_add_add_mul_sub_lt {x x₁ x₂ y y₁ y₂ : 𝕜} (hx₁ : |x₁| ≤ x) (hx₂ : |x₂| ≤ x)
    (hy₁ : |y₁| ≤ y) (hy₂ : |y₂| ≤ y) (hx : |x₁| < x ∨ |x₂| < x) (hy : |y₁| < y ∨ |y₂| < y) :
    |x₁ * (y₁ + y₂) + x₂ * (y₁ - y₂)| < 2 * (x * y) := by
  have h : |y₁ + y₂| + |y₁ - y₂| ≤ 2 * y := by grind
  have h₁ : |y₁ + y₂| < 2 * y := by grind
  have h₂ : |y₁ - y₂| < 2 * y := by grind
  grw [abs_add_le, abs_mul, abs_mul]
  obtain hx | hx := hx <;>
    nlinarith [abs_nonneg x₁, abs_nonneg x₂, abs_nonneg (y₁ + y₂), abs_nonneg (y₁ - y₂)]

/-- A linear functional that is positive on the tensors `x ⊗ₜ y` with `x ∈ C` and `y ∈ D` nonzero
is positive on the nonzero elements of the minimal tensor product of `C` and `D`. -/
private theorem eq_zero_or_pos_of_mem_minTensorProduct {C : PointedCone 𝕜 E}
    {D : PointedCone 𝕜 F} (W : E ⊗[𝕜] F →ₗ[𝕜] 𝕜)
    (hW : ∀ x ∈ C, ∀ y ∈ D, x ≠ 0 → y ≠ 0 → 0 < W (x ⊗ₜ y)) {z : E ⊗[𝕜] F}
    (hz : z ∈ minTensorProduct C D) : z = 0 ∨ 0 < W z := by
  induction hz using Submodule.closure_induction with
  | zero => exact .inl rfl
  | add x y _ _ hx hy => grind
  | smul_mem r _ h =>
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [← Nonneg.coe_smul, smul_tmul']
    exact or_iff_not_imp_left.mpr fun h0 ↦ hW _ (C.smul_mem r.val_nonneg hx) y hy
      (fun h ↦ h0 (by simp [h])) fun h ↦ h0 (by simp [h])

/-- If `C'` and `D'` are the images of `C` and `D` under injective linear maps, and the minimal and
maximal tensor products of `C'` and `D'` agree, then so do those of `C` and `D`. -/
private theorem minTensorProduct_eq_max_of_map_eq {E' F' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    [AddCommGroup F'] [Module 𝕜 F'] {C : PointedCone 𝕜 E} {D : PointedCone 𝕜 F}
    {C' : PointedCone 𝕜 E'} {D' : PointedCone 𝕜 F'} {f : E →ₗ[𝕜] E'} {g : F →ₗ[𝕜] F'}
    (hf : Function.Injective f) (hg : Function.Injective g) (hC : C.map f = C') (hD : D.map g = D')
    (h : minTensorProduct C' D' = maxTensorProduct C' D') :
    minTensorProduct C D = maxTensorProduct C D := by
  subst hC hD
  refine (minTensorProduct_le_maxTensorProduct C D).antisymm fun z hz ↦ ?_
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨g', hg'⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  have := minTensorProduct_map_le f' g' _ _
    ⟨_, h ▸ maxTensorProduct_map_le f g C D ⟨z, hz, rfl⟩, rfl⟩
  simpa [PointedCone.map_map, hf', hg', ← LinearMap.comp_apply, ← TensorProduct.map_comp] using this

/-- A cone is the image of its preimage in its linear span. -/
private theorem map_comap_span (C : PointedCone 𝕜 E) :
    (C.comap (Submodule.span 𝕜 (C : Set E)).subtype).map (Submodule.span 𝕜 (C : Set E)).subtype =
      C :=
  Submodule.map_comap_eq_self fun x hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩

/-- `C.IsInscribedParallelogram e u v c a b` states that the map `x ↦ (e x, u x, v x)` sends the
nonzero elements of the cone `C` into the cone `|u| ≤ e`, `|v| ≤ e` over a square, off its extreme
rays `|u| = |v| = e`, and that the vertices `c ± a` and `c ± b` of a parallelogram with center
`c ≠ 0` are elements of `C` that are sent into the four facets `u = ± e` and `v = ± e`. The last
condition is stated in the equivalent form `u a = e c`, `e a = u c`, `v b = e c`, `e b = v c`.

This is a variant of the _kite-square sandwichings_ of
{cite "aubrunEntangleabilityCones2021"}[Aubrun et al. 2021], with a parallelogram in place of a
linear right inverse of the map. -/
private structure IsInscribedParallelogram (C : PointedCone 𝕜 E) (e u v : E →ₗ[𝕜] 𝕜)
    (c a b : E) : Prop where
  abs_u_le : ∀ x ∈ C, |u x| ≤ e x
  abs_v_le : ∀ x ∈ C, |v x| ≤ e x
  abs_lt_or : ∀ x ∈ C, x ≠ 0 → |u x| < e x ∨ |v x| < e x
  c_mem : c ∈ C
  c_ne_zero : c ≠ 0
  add_a_mem : c + a ∈ C
  sub_a_mem : c - a ∈ C
  add_b_mem : c + b ∈ C
  sub_b_mem : c - b ∈ C
  u_a : u a = e c
  e_a : e a = u c
  v_b : v b = e c
  e_b : e b = v c

namespace IsInscribedParallelogram

variable {C : PointedCone 𝕜 E} {D : PointedCone 𝕜 F} {e u v : E →ₗ[𝕜] 𝕜} {c a b : E}
  {e' u' v' : F →ₗ[𝕜] 𝕜} {c' a' b' : F}

/-- The two coordinates of the square can be interchanged, together with the two diagonals of the
parallelogram. -/
private theorem swap (h : C.IsInscribedParallelogram e u v c a b) :
    C.IsInscribedParallelogram e v u c b a :=
  ⟨h.abs_v_le, h.abs_u_le, fun x hx hx0 ↦ (h.abs_lt_or x hx hx0).symm, h.c_mem, h.c_ne_zero,
    h.add_b_mem, h.sub_b_mem, h.add_a_mem, h.sub_a_mem, h.v_b, h.e_b, h.u_a, h.e_a⟩

/-- If the minimal and maximal tensor products of `C` and `D` agree, then
`(u b - v a) * (u' b' - v' a')` is positive. It is the value of the functional
`2 • e ⊗ e' - (u ⊗ (u' + v') + v ⊗ (u' - v'))` at the element
`2 • c ⊗ₜ c' + (a ⊗ₜ (a' + b') + b ⊗ₜ (a' - b'))` of the maximal tensor product. -/
private theorem mul_pos_of_minTensorProduct_eq_max (hC : C.IsInscribedParallelogram e u v c a b)
    (hD : D.IsInscribedParallelogram e' u' v' c' a' b')
    (h : minTensorProduct C D = maxTensorProduct C D) :
    0 < (u b - v a) * (u' b' - v' a') := by
  let z : E ⊗[𝕜] F := (2 : 𝕜) • c ⊗ₜ c' + (a ⊗ₜ (a' + b') + b ⊗ₜ (a' - b'))
  let W : E ⊗[𝕜] F →ₗ[𝕜] 𝕜 := dualDistrib 𝕜 E F
    ((2 : 𝕜) • e ⊗ₜ e' - (u ⊗ₜ (u' + v') + v ⊗ₜ (u' - v')))
  have hW : ∀ x ∈ C, ∀ y ∈ D, x ≠ 0 → y ≠ 0 → 0 < W (x ⊗ₜ y) := fun x hx y hy hx0 hy0 ↦ by
    simpa [W] using (abs_lt.mp <| abs_mul_add_add_mul_sub_lt (hC.abs_u_le x hx) (hC.abs_v_le x hx)
      (hD.abs_u_le y hy) (hD.abs_v_le y hy) (hC.abs_lt_or x hx hx0) (hD.abs_lt_or y hy hy0)).2
  have hz : z ∈ minTensorProduct C D := h ▸ mem_maxTensorProduct.mpr fun f hf g hg ↦ by
    have hf' {x : E} (h₁ : c + x ∈ C) (h₂ : c - x ∈ C) : |f x| ≤ f c :=
      abs_le.mpr ⟨by simpa [neg_le_iff_add_nonneg'] using hf h₁, by simpa using hf h₂⟩
    have hg' {y : F} (h₁ : c' + y ∈ D) (h₂ : c' - y ∈ D) : |g y| ≤ g c' :=
      abs_le.mpr ⟨by simpa [neg_le_iff_add_nonneg'] using hg h₁, by simpa using hg h₂⟩
    simpa [z, neg_le_iff_add_nonneg'] using (abs_le.mp <| abs_mul_add_add_mul_sub_le
      (hf' hC.add_a_mem hC.sub_a_mem) (hf' hC.add_b_mem hC.sub_b_mem)
      (hg' hD.add_a_mem hD.sub_a_mem) (hg' hD.add_b_mem hD.sub_b_mem)).1
  -- The functional `e ⊗ e'` is positive at `z` by the strict inequality for `c` and `c'`.
  have hz0 : z ≠ 0 := fun hz0 ↦ by
    have h₀ := (abs_lt.mp <| abs_mul_add_add_mul_sub_lt
      (hC.abs_u_le c hC.c_mem) (hC.abs_v_le c hC.c_mem) (hD.abs_u_le c' hD.c_mem)
      (hD.abs_v_le c' hD.c_mem) (hC.abs_lt_or c hC.c_mem hC.c_ne_zero)
      (hD.abs_lt_or c' hD.c_mem hD.c_ne_zero)).1
    have h₁ : dualDistrib 𝕜 E F (e ⊗ₜ e') z = 0 := by rw [hz0, map_zero]
    simp [z, hC.e_a, hC.e_b, hD.e_a, hD.e_b] at h₁
    linarith
  convert (eq_zero_or_pos_of_mem_minTensorProduct W hW hz).resolve_left hz0
  simp [W, z, hC.u_a, hC.e_a, hC.v_b, hC.e_b, hD.u_a, hD.e_a, hD.v_b, hD.e_b]
  ring

end IsInscribedParallelogram

/-- If cones `C` and `D` both admit functionals and points satisfying `IsInscribedParallelogram`,
then their minimal and maximal tensor products differ. -/
private theorem minTensorProduct_ne_max_of_isInscribedParallelogram
    {C : PointedCone 𝕜 E} {D : PointedCone 𝕜 F} {e u v : E →ₗ[𝕜] 𝕜} {c a b : E}
    {e' u' v' : F →ₗ[𝕜] 𝕜} {c' a' b' : F} (hC : C.IsInscribedParallelogram e u v c a b)
    (hD : D.IsInscribedParallelogram e' u' v' c' a' b') :
    minTensorProduct C D ≠ maxTensorProduct C D := fun h ↦ by
  -- Interchanging `u` with `v` and `a` with `b` changes the sign of the first factor.
  linarith [hC.mul_pos_of_minTensorProduct_eq_max hD h,
    hC.swap.mul_pos_of_minTensorProduct_eq_max hD h]

end Algebra

end PointedCone

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- A segment from a point of `F` to a point of the affine span of `F` that is not in `F` meets the
intrinsic frontier of `F`. -/
private theorem exists_lineMap_mem_intrinsicFrontier {F : Set E} {x y : E} (hx : x ∈ F)
    (hy : y ∈ affineSpan ℝ F) (hyF : y ∉ F) :
    ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ intrinsicFrontier ℝ F := by
  let γ : unitInterval → affineSpan ℝ F := fun t ↦
    ⟨AffineMap.lineMap x y (t : ℝ), AffineMap.lineMap_mem _ (subset_affineSpan ℝ F hx) hy⟩
  have hγ : Continuous γ := by fun_prop
  obtain ⟨t, ht⟩ : (frontier (γ ⁻¹' ((↑) ⁻¹' F))).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨0, by simpa [γ]⟩,
      (ne_univ_iff_exists_notMem _).mpr ⟨1, by simpa [γ]⟩⟩
  exact ⟨t, t.property, γ t, hγ.frontier_preimage_subset _ ht, rfl⟩

variable [T2Space E] [FiniteDimensional ℝ E]

/-- For every nonzero element `u` of a closed salient cone `C` with nonempty interior there is a
functional `p`, nonnegative on `C` and positive at `u`, such that `b • u + v` is an interior point
of `C` for some `b > 0` and `v ∈ C ∩ ker p`, and such that `c • u + w` with `w` in the span of
`C ∩ ker p` lies in `C` only if `w` does. -/
private theorem exists_exposed_face (C : ProperCone ℝ E) (hs : C.IsPointed)
    (hCi : (interior (C : Set E)).Nonempty) {u : E} (hu : u ∈ C) (hu0 : u ≠ 0) :
    ∃ p : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ p x) ∧ 0 < p u ∧
      (∃ v ∈ C, p v = 0 ∧ ∃ b : ℝ, 0 < b ∧ b • u + v ∈ interior (C : Set E)) ∧
      ∀ w ∈ Submodule.span ℝ ((C : Set E) ∩ p ⁻¹' {0}), ∀ c : ℝ, c • u + w ∈ C → w ∈ C := by
  have hc : Convex ℝ (C : Set E) := C.toPointedCone.convex
  -- Choose an exposed face `F` of `C` that meets the open set `U = ℝ u + interior C` and satisfies
  -- `F ∩ U ⊆ intrinsicInterior ℝ F`.
  obtain ⟨z₀, hz₀⟩ := hCi
  obtain ⟨F, hF, ⟨v, hvF, hvU⟩, hFU⟩ := C.isClosed.exists_isExposed_inter_subset_intrinsicInterior
    hc (isOpen_interior.add_left (s := (ℝ ∙ u : Set E)))
    ⟨z₀, interior_subset hz₀, 0, zero_mem _, z₀, hz₀, zero_add z₀⟩
  obtain ⟨_, hb, z, hz, hzv⟩ := hvU
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hb
  -- The face `F` is the zero set in `C` of a functional `p` that is nonnegative on `C`.
  obtain ⟨p, hp, rfl⟩ : ∃ p : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ p x) ∧ F = (C : Set E) ∩ p ⁻¹' {0} := by
    obtain ⟨l, rfl⟩ := hF ⟨v, hvF⟩
    have hlv : l v = 0 := le_antisymm (by simpa using hvF.2 _ (C.add_mem hvF.1 hvF.1))
      (by simpa using hvF.2 0 C.zero_mem)
    have hl : ∀ x ∈ C, l x ≤ 0 := fun x hx ↦ hlv ▸ hvF.2 x hx
    exact ⟨-l, by simpa using hl, Set.ext fun x ↦ and_congr_right fun hx ↦
      ⟨fun h ↦ by simpa using (hl x hx).antisymm (hlv ▸ h v hvF.1),
        fun h y hy ↦ (hl y hy).trans_eq (by simpa using h : l x = 0).symm⟩⟩
  set F : Set E := (C : Set E) ∩ p ⁻¹' {0}
  have key (w : E) (hw : w ∈ Submodule.span ℝ F) (c : ℝ) (hcw : c • u + w ∈ C) : w ∈ C := by
    -- Otherwise the segment from `v` to `w` meets the intrinsic frontier of `F` at a point of `U`.
    by_contra hwC
    replace hw : w ∈ affineSpan ℝ F := by
      rwa [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ F ⟨C.zero_mem, map_zero p⟩)]
    obtain ⟨t, ht, hy⟩ := exists_lineMap_mem_intrinsicFrontier hvF hw fun h ↦ hwC h.1
    have hyF := intrinsicFrontier_subset (hF.isClosed C.isClosed) hy
    have ht1 : t < 1 := ht.2.lt_of_ne fun h ↦ hwC (by simpa [h] using hyF.1)
    refine ((intrinsicClosure_sdiff_intrinsicInterior F).ge hy).2 (hFU ⟨hyF,
      ((1 - t) * b - t * c) • u, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u), _,
      hc.combo_interior_self_mem_interior hz hcw (sub_pos.mpr ht1) ht.1 (sub_add_cancel 1 t), ?_⟩)
    simp only [AffineMap.lineMap_apply_module, ← hzv]
    module
  have hpu : 0 < p u := (hp u hu).lt_of_ne' fun hpu ↦
    hu0 (hs u hu (key _ (neg_mem (Submodule.subset_span ⟨hu, hpu⟩)) 1 (by simp)))
  refine ⟨p, hp, hpu, ⟨v, hvF.1, hvF.2, |b| + 1, by positivity, ?_⟩, key⟩
  have hd : 0 ≤ |b| + 1 + b := by linarith [neg_abs_le b]
  rw [← hzv, ← add_assoc, ← add_smul]
  exact interior_mono (add_subset_iff.mpr fun _ hx _ hy ↦ C.add_mem hx hy)
    (subset_interior_add_right (add_mem_add (C.smul_mem hu hd) hz))

/-- A cone that spans the whole space has nonempty interior in finite dimensions. -/
private theorem interior_nonempty_of_span_eq_top (C : PointedCone ℝ E)
    (hC : Submodule.span ℝ (C : Set E) = ⊤) : (interior (C : Set E)).Nonempty := by
  -- The vectors with positive coordinates in a basis contained in `C` form an open subset of `C`.
  let b := Module.Basis.ofSpan hC.ge
  have hb (i) : b i ∈ C := Module.Basis.ofSpan_subset hC.ge ⟨i, rfl⟩
  let := FiniteDimensional.fintypeBasisIndex b
  refine ⟨∑ i, b i, interior_maximal (t := b.equivFunL ⁻¹' univ.pi fun _ ↦ Ioi 0) (fun x hx ↦ ?_)
    ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi).preimage b.equivFunL.continuous) ?_⟩
  · rw [← b.sum_equivFun x]
    exact C.sum_mem fun i _ ↦ C.smul_mem (hx i trivial).le (hb i)
  · simp

/-- A closed cone whose base has linearly independent extreme points is simplicial. -/
private theorem isSimplicial_of_linearIndepOn (C : ProperCone ℝ E)
    {f : StrongDual ℝ E} (hf : ∀ x ∈ C, x ≠ 0 → 0 < f x)
    (hli : LinearIndepOn ℝ id (((C : Set E) ∩ f ⁻¹' {1}).extremePoints ℝ)) :
    C.toPointedCone.IsSimplicial := by
  have := isNormableSpace_of_finiteDimensional (𝕜 := ℝ) (E := E)
  set K : Set E := (C : Set E) ∩ f ⁻¹' {1}
  have hfin : (K.extremePoints ℝ).Finite := hli.setFinite
  have hhull : convexHull ℝ (K.extremePoints ℝ) = K := by
    rw [← (hfin.isClosed_convexHull ℝ).closure_eq, closure_convexHull_extremePoints
      (C.isCompact_inter_preimage_singleton hf 1)
      (C.toPointedCone.convex.inter ((convex_singleton 1).linear_preimage f.toLinearMap))]
  refine ⟨_, hfin, hli, le_antisymm
    (Submodule.span_le.mpr fun x hx ↦ (extremePoints_subset hx).1) fun x hx ↦ ?_⟩
  obtain rfl | hx0 := eq_or_ne x 0
  · exact zero_mem _
  obtain ⟨t, ⟨ht, htK⟩, -⟩ :=
    C.toPointedCone.existsUnique_smul_mem_inter_preimage_one hx (hf x hx hx0)
  exact (PointedCone.smul_mem_iff _ ht).mp
    (convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ _).convex (hhull.ge htK))

/-- A closed salient cone `C` that is not simplicial has an exposed ray, spanned by `u`, such that
`u` is a linear combination of elements of `C` that lie in exposed faces not containing `u`. -/
private theorem exists_exposed_ray_mem_span (C : ProperCone ℝ E) (hs : C.IsPointed)
    (hns : ¬ C.toPointedCone.IsSimplicial) :
    ∃ u ∈ C, u ≠ 0 ∧
      (∃ q : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ q x) ∧ ∀ x ∈ C, q x = 0 ↔ x ∈ ℝ ∙ u) ∧
      u ∈ Submodule.span ℝ
        {a | a ∈ C ∧ ∃ g : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ g x) ∧ g a = 0 ∧ 0 < g u} := by
  obtain ⟨f, hf⟩ := C.isPointed_iff_exists_forall_pos.mp hs
  let K : Set E := (C : Set E) ∩ f ⁻¹' {1}
  have hK : IsClosed K := (C.isCompact_inter_preimage_singleton hf 1).isClosed
  have hKc : Convex ℝ K :=
    C.toPointedCone.convex.inter ((convex_singleton 1).linear_preimage f.toLinearMap)
  have hexp {a : E} (ha : a ∈ K.exposedPoints ℝ) :
      ∃ g : StrongDual ℝ E, (∀ x ∈ C, 0 ≤ g x) ∧ ∀ x ∈ C, g x = 0 ↔ x ∈ ℝ ∙ a := by
    obtain ⟨⟨_, hfa : f a = 1⟩, l, hl⟩ := ha
    have hg {x : E} (hx : x ∈ C) : 0 ≤ (l a • f - l) x ∧ ((l a • f - l) x = 0 → x ∈ ℝ ∙ a) := by
      obtain rfl | hx0 := eq_or_ne x 0
      · simp
      obtain ⟨t, ⟨ht, htK⟩, -⟩ :=
        C.toPointedCone.existsUnique_smul_mem_inter_preimage_one hx (hf x hx hx0)
      have hfx : t * f x = 1 := by simpa using htK.2
      have hgt : t * (l a • f - l) x = l a - l (t • x) := by
        simp
        linear_combination l a * hfx
      refine ⟨nonneg_of_mul_nonneg_right (hgt ▸ sub_nonneg.mpr (hl _ htK).1) ht, fun h ↦ ?_⟩
      rw [h, mul_zero, eq_comm, sub_eq_zero] at hgt
      exact ((ℝ ∙ a).smul_mem_iff ht.ne').mp
        (Submodule.mem_span_singleton.mpr ⟨1, by rw [one_smul, (hl _ htK).2 hgt.le]⟩)
    refine ⟨l a • f - l, fun x hx ↦ (hg hx).1, fun x hx ↦ ⟨(hg hx).2, fun h ↦ ?_⟩⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    simp [hfa, mul_comm]
  -- Some exposed point `u` of the base `K` lies in the span of the others. Otherwise the exposed
  -- points are finitely many, and are all the extreme points by Straszewicz's theorem.
  obtain ⟨u, hu, huspan⟩ : ∃ u ∈ K.exposedPoints ℝ,
      u ∈ Submodule.span ℝ (K.exposedPoints ℝ \ {u}) := by
    by_contra! h
    have hli : LinearIndepOn ℝ id (K.exposedPoints ℝ) :=
      linearIndepOn_iff_notMem_span.mpr (by simpa using h)
    exact hns (isSimplicial_of_linearIndepOn C hf
      (hli.mono ((hK.extremePoints_subset_closure_exposedPoints hKc).trans
        hli.setFinite.isClosed.closure_subset)))
  have huK : u ∈ K := exposedPoints_subset hu
  have hfu : f u = 1 := huK.2
  refine ⟨u, huK.1, fun h ↦ by simp [h] at hfu, hexp hu, Submodule.span_mono ?_ huspan⟩
  rintro a ⟨ha, hau⟩
  have haK : a ∈ K := exposedPoints_subset ha
  obtain ⟨g, hg, hga⟩ := hexp ha
  refine ⟨haK.1, g, hg, (hga a haK.1).mpr (Submodule.mem_span_singleton_self a),
    (hg u huK.1).lt_of_ne' fun h ↦ hau ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ((hga u huK.1).mp h)
  have hc : c = 1 := by simpa [show f a = 1 from haK.2] using hfu
  simp [hc]

/-- Let `p` and `q` be functionals, nonnegative on a closed cone `C`, whose sum is positive on the
nonzero elements of `C`. If a proper subspace `V` contains a nonzero interior point of `C`, and
`C ∩ V` is the sum of the exposed faces `C ∩ ker q` and `C ∩ ker p`, then `C` admits
functionals and points satisfying `PointedCone.IsInscribedParallelogram`. -/
private theorem exists_isInscribedParallelogram_of_faces (C : ProperCone ℝ E)
    {p q : StrongDual ℝ E} {V : Submodule ℝ E} {z : E} (hp : ∀ x ∈ C, 0 ≤ p x)
    (hq : ∀ x ∈ C, 0 ≤ q x) (hpq : ∀ x ∈ C, x ≠ 0 → 0 < (p + q) x) (hV : V ≠ ⊤)
    (hz : z ∈ interior (C : Set E)) (hz0 : z ≠ 0) (hzV : z ∈ V)
    (hker : ∀ x ∈ C, p x = 0 ∨ q x = 0 → x ∈ V)
    (hdec : ∀ x ∈ C, x ∈ V → ∃ y ∈ C, ∃ w ∈ C, q y = 0 ∧ p w = 0 ∧ y + w = x) :
    ∃ (e u v : E →ₗ[ℝ] ℝ) (c a b : E), C.toPointedCone.IsInscribedParallelogram e u v c a b := by
  have : Nontrivial (E ⧸ V) := Submodule.Quotient.nontrivial_iff.mpr hV
  have : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
  let π : E →L[ℝ] E ⧸ V := V.mkQL
  have hπ {x : E} : π x = 0 ↔ x ∈ V := Submodule.Quotient.mk_eq_zero V
  set H : StrongDual ℝ E := p + q
  let K : Set E := (C : Set E) ∩ H ⁻¹' {1}
  have hK : IsCompact K := C.isCompact_inter_preimage_singleton hpq 1
  have hKc : Convex ℝ K :=
    C.toPointedCone.convex.inter ((convex_singleton 1).linear_preimage H.toLinearMap)
  -- For `x` near `0`, the point `g x` lies in `C`, and `(H z)⁻¹ • g x` is a point of `K` whose
  -- image under `π` is `π x`.
  have h0 : π '' K ∈ 𝓝 (0 : E ⧸ V) := by
    have hHz : 0 < H z := hpq z (interior_subset hz) hz0
    let g : E → E := fun x ↦ z + H z • x - H x • z
    have hg : Continuous g := by fun_prop
    have hgC : g ⁻¹' (C : Set E) ∈ 𝓝 0 :=
      hg.continuousAt.preimage_mem_nhds (by simpa [g] using mem_interior_iff_mem_nhds.mp hz)
    refine Filter.mem_of_superset (map_zero π ▸
      IsOpenMap.image_mem_nhds (f := π) V.isOpenMap_mkQ hgC) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(H z)⁻¹ • g x, ⟨C.smul_mem hx (inv_nonneg.mpr hHz.le),
      by simp [g, mul_comm, hHz.ne']⟩, by simp [g, hπ.mpr hzV, hHz.ne']⟩
  -- An affine diameter of `π '' K` through `0`, with endpoints `π y₂` and `π y₁`.
  obtain ⟨_, ⟨y₂, hy₂, rfl⟩, _, ⟨y₁, hy₁, rfl⟩, ⟨s, t, hs, ht, hst, hseg⟩, l, hl, hmax, hmin⟩ :=
    (hK.image π.continuous).exists_mem_segment_isMaxOn_isMinOn
      (hKc.linear_image π.toLinearMap) ⟨0, mem_interior_iff_mem_nhds.mpr h0⟩ (mem_of_mem_nhds h0)
  have h0' : l '' (π '' K) ∈ 𝓝 0 := map_zero l ▸ (l.isOpenMap_of_ne_zero hl).image_mem_nhds h0
  obtain ⟨_, hlt, x₁, hx₁, rfl⟩ := Filter.Eventually.exists_lt h0'
  obtain ⟨_, hgt, x₂, hx₂, rfl⟩ := Filter.Eventually.exists_gt h0'
  -- `L` vanishes on `V`, and `m * H x ≤ L x ≤ M * H x` for all `x ∈ C`.
  let L : StrongDual ℝ E := l ∘L π
  have hLV {x : E} (hx : x ∈ V) : L x = 0 := by simp [L, hπ.mpr hx]
  let m : ℝ := L y₁
  let M : ℝ := L y₂
  have hm0 : m < 0 := (hmin hx₁).trans_lt hlt
  have hM0 : 0 < M := hgt.trans_le (hmax hx₂)
  have hd : 0 < M - m := by linarith
  have hL {x : E} (hx : x ∈ C) : m * H x ≤ L x ∧ L x ≤ M * H x := by
    obtain rfl | hx0 := eq_or_ne x 0
    · simp
    obtain ⟨r, ⟨hr, hrK⟩, -⟩ :=
      C.toPointedCone.existsUnique_smul_mem_inter_preimage_one hx (hpq x hx hx0)
    have hrH : r * H x = 1 := by simpa using hrK.2
    have h₁ : m ≤ L (r • x) := hmin (mem_image_of_mem π hrK)
    have h₂ : L (r • x) ≤ M := hmax (mem_image_of_mem π hrK)
    rw [map_smul, smul_eq_mul] at h₁ h₂
    exact ⟨le_of_mul_le_mul_left (by linear_combination h₁ + m * hrH) hr,
      le_of_mul_le_mul_left (by linear_combination h₂ - M * hrH) hr⟩
  have hy₁H : H y₁ = 1 := hy₁.2
  have hy₂H : H y₂ = 1 := hy₂.2
  have hsy₂ : s • y₂ ∈ C := C.smul_mem hy₂.1 hs
  have hty₁ : t • y₁ ∈ C := C.smul_mem hy₁.1 ht
  have hc : s • y₂ + t • y₁ ∈ C := C.add_mem hsy₂ hty₁
  obtain ⟨y, hy, w, hw, hqy, hpw, hyw⟩ := hdec _ hc (hπ.mp (by simpa using hseg))
  -- The vertices are twice the points `y` and `w`, and `s • y₂` and `t • y₁`.
  exact ⟨((M - m) • H : StrongDual ℝ E), ((M - m) • (p - q) : StrongDual ℝ E),
    ((2 : ℝ) • L - (M + m) • H : StrongDual ℝ E), s • y₂ + t • y₁, y - w, s • y₂ - t • y₁,
    { abs_u_le x hx := by
        have : |p x - q x| ≤ p x + q x :=
          abs_sub_le_iff.mpr ⟨by linarith [hq x hx], by linarith [hp x hx]⟩
        simpa [H, abs_mul, abs_of_pos hd, mul_add] using mul_le_mul_of_nonneg_left this hd.le
      abs_v_le x hx := by
        have := hL hx
        exact abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
      abs_lt_or x hx hx0 := by
        by_cases hx' : p x = 0 ∨ q x = 0
        · right
          have hHx : 0 < H x := hpq x hx hx0
          have : |M + m| < M - m := abs_lt.mpr ⟨by linarith, by linarith⟩
          simpa [hLV (hker x hx hx'), abs_mul, abs_of_pos hHx] using
            mul_lt_mul_of_pos_right this hHx
        · left
          push Not at hx'
          have hpx := (hp x hx).lt_of_ne' hx'.1
          have hqx := (hq x hx).lt_of_ne' hx'.2
          have : |p x - q x| < p x + q x := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
          simpa [H, abs_mul, abs_of_pos hd, mul_add] using mul_lt_mul_of_pos_left this hd
      c_mem := hc
      c_ne_zero h := by simpa [hy₁H, hy₂H, hst] using congrArg H h
      add_a_mem := by
        rw [← hyw, add_add_sub_cancel]
        exact C.add_mem hy hy
      sub_a_mem := by
        rw [← hyw, add_sub_sub_cancel]
        exact C.add_mem hw hw
      add_b_mem := by
        rw [add_add_sub_cancel]
        exact C.add_mem hsy₂ hsy₂
      sub_b_mem := by
        rw [add_sub_sub_cancel]
        exact C.add_mem hty₁ hty₁
      u_a := by simp [← hyw, H, hqy, hpw, mul_add]
      e_a := by simp [← hyw, H, hqy, hpw, sub_eq_add_neg]
      v_b := by
        simp [hy₁H, hy₂H, m, M]
        ring
      e_b := by
        simp [hy₁H, hy₂H, m, M]
        ring }⟩

/-- A closed, salient cone that is not simplicial and spans the whole space admits functionals and
points satisfying `PointedCone.IsInscribedParallelogram`. -/
private theorem exists_isInscribedParallelogram (C : ProperCone ℝ E) (hs : C.IsPointed)
    (hgen : Submodule.span ℝ (C : Set E) = ⊤) (hns : ¬ C.toPointedCone.IsSimplicial) :
    ∃ (e u v : E →ₗ[ℝ] ℝ) (c a b : E), C.toPointedCone.IsInscribedParallelogram e u v c a b := by
  obtain ⟨u, hu, hu0, ⟨q, hq, hqu⟩, huspan⟩ := exists_exposed_ray_mem_span C hs hns
  obtain ⟨p, hp, hpu, ⟨v, hv, hpv, b, hb, hz⟩, hF⟩ := exists_exposed_face C hs
    (interior_nonempty_of_span_eq_top C.toPointedCone hgen) hu hu0
  let V : Submodule ℝ E := Submodule.span ℝ (insert u ((C : Set E) ∩ p ⁻¹' {0}))
  have huV : u ∈ V := Submodule.subset_span (mem_insert_self u _)
  have hpV {x : E} (hx : x ∈ C) (hpx : p x = 0) : x ∈ V := Submodule.subset_span (.inr ⟨hx, hpx⟩)
  have hdec {x : E} (hx : x ∈ C) (hxV : x ∈ V) :
      ∃ c : ℝ, 0 ≤ c ∧ ∃ w ∈ C, p w = 0 ∧ c • u + w = x := by
    obtain ⟨c, w, hw, rfl⟩ := Submodule.mem_span_insert.mp hxV
    have hpw : p w = 0 := (Submodule.span_le (p := p.ker)).mpr inter_subset_right hw
    exact ⟨c, by simpa [hpw, hpu] using hp _ hx, w, hF w hw c hx, hpw, rfl⟩
  refine exists_isInscribedParallelogram_of_faces C hp hq (fun x hx hx0 ↦ ?_) (V := V)
    (fun hV ↦ hpu.ne' ?_) hz (fun h ↦ ?_) (V.add_mem (V.smul_mem b huV) (hpV hv hpv)) ?_
    fun x hx hxV ↦ ?_
  · refine (add_nonneg (hp x hx) (hq x hx)).lt_of_ne' fun h ↦ hx0 ?_
    obtain ⟨hpx, hqx⟩ := (add_eq_zero_iff_of_nonneg_left (hp x hx) (hq x hx)).mp h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ((hqu x hx).mp hqx)
    simp [show c = 0 by simpa [hpu.ne'] using hpx]
  · -- If `V = ⊤`, then `p` vanishes on every exposed face of `C` that does not contain `u`.
    refine (Submodule.span_le (p := p.ker)).mpr ?_ huspan
    rintro a ⟨ha, g, hg, hga, hgu⟩
    obtain ⟨c, hc, w, hw, hpw, rfl⟩ := hdec ha (hV ▸ Submodule.mem_top)
    have hc0 : c = 0 := by
      rw [map_add, map_smul, smul_eq_mul] at hga
      nlinarith [hg w hw]
    simp [hc0, hpw]
  · simpa [hpv, hb.ne', hpu.ne'] using congrArg p h
  · rintro x hx (hpx | hqx)
    · exact hpV hx hpx
    · exact (Submodule.span_singleton_le_iff_mem u V).mpr huV ((hqu x hx).mp hqx)
  · obtain ⟨c, hc, w, hw, hpw, rfl⟩ := hdec hx hxV
    exact ⟨c • u, C.smul_mem hu hc, w, hw,
      by simp [(hqu u hu).mpr (Submodule.mem_span_singleton_self u)], hpw, rfl⟩

/-- If a closed, salient cone is not simplicial, then its preimage in its linear span admits
functionals and points satisfying `PointedCone.IsInscribedParallelogram`. -/
private theorem exists_isInscribedParallelogram_comap_span (C : ProperCone ℝ E) (hs : C.IsPointed)
    (hns : ¬ C.toPointedCone.IsSimplicial) :
    ∃ (e u v : Submodule.span ℝ (C : Set E) →ₗ[ℝ] ℝ) (c a b : Submodule.span ℝ (C : Set E)),
      (C.toPointedCone.comap (Submodule.span ℝ (C : Set E)).subtype).IsInscribedParallelogram
        e u v c a b := by
  refine exists_isInscribedParallelogram (C.comap (Submodule.span ℝ (C : Set E)).subtypeL)
    (fun x hx hx' ↦ Subtype.ext (hs _ hx hx')) Submodule.span_span_coe_preimage fun h ↦ hns ?_
  exact C.toPointedCone.map_comap_span ▸ h.map (Submodule.injective_subtype _)

end

public section

namespace ProperCone

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [FiniteDimensional ℝ F]

open PointedCone in
/-- *Barker's conjecture*: the minimal and maximal tensor products of two closed, salient cones in
finite-dimensional real spaces agree if and only if one of the cones is simplicial. -/
theorem minTensorProduct_eq_max_iff (C : ProperCone ℝ E) (D : ProperCone ℝ F)
    (hCs : C.IsPointed) (hDs : D.IsPointed) :
    minTensorProduct C.toPointedCone D.toPointedCone =
      maxTensorProduct C.toPointedCone D.toPointedCone ↔
    C.toPointedCone.IsSimplicial ∨ D.toPointedCone.IsSimplicial := by
  have := C.t2Space_of_isPointed hCs
  have := D.t2Space_of_isPointed hDs
  constructor
  · intro h
    by_contra! hn
    obtain ⟨_, _, _, _, _, _, hC⟩ := exists_isInscribedParallelogram_comap_span C hCs hn.1
    obtain ⟨_, _, _, _, _, _, hD⟩ := exists_isInscribedParallelogram_comap_span D hDs hn.2
    exact minTensorProduct_ne_max_of_isInscribedParallelogram hC hD <|
      minTensorProduct_eq_max_of_map_eq (Submodule.injective_subtype _)
        (Submodule.injective_subtype _) C.toPointedCone.map_comap_span
        D.toPointedCone.map_comap_span h
  · rintro (h | h)
    · exact (minTensorProduct_eq_max_iff_of_simplicial_left C.toPointedCone D h).mpr (.inr hDs)
    · exact (minTensorProduct_eq_max_iff_of_simplicial_right C D.toPointedCone h).mpr (.inr hCs)

end ProperCone
