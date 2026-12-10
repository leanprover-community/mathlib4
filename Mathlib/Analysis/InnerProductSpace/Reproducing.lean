/-
Copyright (c) 2026 Hampus Nyberg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hampus Nyberg, Yaël Dillies
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Reproducing Kernel Hilbert Spaces

This file defines vector-valued reproducing Kernel Hilbert spaces, which are Hilbert spaces of
functions, as well as characterizing these spaces in terms of infinite-dimensional
positive semidefinite matrices.

## Main definitions

- `RKHS`: the class of reproducing kernel Hilbert spaces
- `RKHS.eval`: the evaluation operator of a RKHS.
- `RKHS.kerFun`: the kernel functions of a RKHS.
- `RKHS.kernel`: the kernel of a RKHS as a matrix.
- `RKHS.OfKernel`: RKHS constructed from a positive semidefinite matrix.
- `RKHS.outerKernel`: the kernel generated from a function `f : X → V` with the rank-one operators
  `⟪f y, ·⟫ • f x` as its entries.

## Main results

- `RKHS.kerFun_dense`: the kernel functions are dense in the Hilbert space.
- `RKHS.hasSum_outerKernel_apply`: the kernel is the (pointwise) sum of the outer kernels
  `outerKernel 𝕜 (b i)` over any Hilbert basis `b`.
- `RKHS.mem_topologicalClosure_span_kerFun`: the representer theorem -- a regularized minimizer
    lies in the closed span of the kernel sections at the data points.
- `RKHS.posSemidef_kernel`: The kernel is positive semidefinite.
- `RKHS.continuous_tfae`: The joint continuity of the kernel, the continuity of the evaluation map
  and continuity of the kernel functions are all equivalent.
- `RKHS.kernel_ofKernel`: The kernel of the constructed RKHS `OfKernel` is equal to the matrix,
  this is essentially Moore's theorem.
- `RKHS.RKHSSubmodule`: a complete submodule of an RKHS is again an RKHS.
- `RKHS.kerFun_submodule`: the kernel functions of a submodule RKHS are an orthogonal projection of
  the kernel functions of the full RKHS.
- `RKHS.kernel_submodule`: the kernel of the submodule RKHS is formed by composing the adjoint of
  the kernel function of the full RKHS with a star projection acting on the kernel function of the
  full RKHS.

## TODO

- Privatize `RKHS.H₀`

## References

* [Paulsen, Vern I. and Raghupathi, Mrinal,
  *An introduction to the theory of reproducing kernel Hilbert spaces*][MR3526117]
-/

public noncomputable section

open ContinuousLinearMap InnerProductSpace Submodule Filter

open scoped ComplexConjugate Topology

/--
A reproducing kernel Hilbert space is a Hilbert space with an
injection to functions mapping into another Hilbert space, such that point evaluation is continuous.
-/
class RKHS (𝕜 : outParam Type*) (H : Type*) (X V : outParam Type*) [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] where
  /-- Continuous injection to functions from the reproducing kernel Hilbert space `H` to functions
  from the domain `X` to the Hilbert space `V` -/
  coeCLM (𝕜) : H →L[𝕜] X → V
  coeCLM_injective : Function.Injective (coeCLM : H → X → V)

namespace RKHS

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [RKHS 𝕜 H X V]

/-
It is essential for performance that synthesizing `FunLike` instances is fast.
So, we need to be careful with the following generic `FunLike` instance.
To ensure that it fails quickly, we ensure its first subgoal is `RKHS 𝕜 H X V` instead of
something like `RCLike 𝕜` (which has many more available instances and will fail slowly).
Lean's algorithm that determines this synth order mistakenly rejects this,
so we have to set `synthInstance.checkSynthOrder` to false.
-/
set_option synthInstance.checkSynthOrder false in
/--
Each element of a reproducing kernel Hilbert space may be coerced into a function.
-/
@[macro_inline]
instance {𝕜 H X V : Type*} {_ : RCLike 𝕜} {_ : NormedAddCommGroup V} {_ : InnerProductSpace 𝕜 V}
    {_ : NormedAddCommGroup H} {_ : InnerProductSpace 𝕜 H} [RKHS 𝕜 H X V] : FunLike H X V where
  coe f := coeCLM 𝕜 f
  coe_injective := coeCLM_injective

@[ext]
lemma ext {f g : H} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp]
lemma coeCLM_apply (f : H) : coeCLM 𝕜 f = f := rfl

@[simp]
lemma coe_zero : ⇑(0 : H) = 0 := (coeCLM 𝕜).map_zero ..

@[simp]
lemma coe_add (f g : H) : ⇑(f + g) = f + g := (coeCLM 𝕜).map_add ..

@[simp]
lemma coe_sub (f g : H) : ⇑(f - g) = f - g := (coeCLM 𝕜).map_sub (M₂ := X → V) ..

@[simp]
lemma coe_neg (f : H) : ⇑(-f) = -f := (coeCLM 𝕜).map_neg (M₂ := X → V) ..

@[simp]
lemma coe_smul (f : H) (c : 𝕜) : ⇑(c • f) = c • f := (coeCLM 𝕜).map_smul ..

variable (H) in
/-- Point evaluation `fun f ↦ f x`. -/
def eval (x : X) : H →L[𝕜] V := .proj x ∘L coeCLM 𝕜

lemma eval_def (x : X) : eval H x = .proj x ∘L coeCLM 𝕜 := by rfl

@[simp]
lemma eval_apply (x : X) (f : H) : eval H x f = f x := by rfl

@[fun_prop]
lemma continuous_eval_const (x : X) : Continuous (fun (f : H) ↦ f x) := (eval H x).continuous

@[deprecated (since := "2026-08-19")]
alias continuous_eval := continuous_eval_const

variable (H) [CompleteSpace H] [CompleteSpace V]

/-- The kernel functions of a reproducing kernel Hilbert space are the adjoint of the point
evaluation. -/
def kerFun (x : X) : V →L[𝕜] H := (eval H x).adjoint

lemma kerFun_eq_adjoint_eval (x : X) : kerFun H x = (eval H x).adjoint := by rfl

lemma kerFun_def (x : X) : kerFun H x = (.proj x ∘L coeCLM 𝕜).adjoint := by rfl

/-- The kernel of a reproducing kernel Hilbert space is a matrix of entries given by the
kernel functions. -/
def kernel : Matrix X X (V →L[𝕜] V) := .of fun x y ↦ (kerFun H x).adjoint ∘L kerFun H y

@[simp]
lemma kerFun_apply (y : X) (v : V) (x : X) : kerFun H y v x = kernel H x y v := by
  simp [kernel, kerFun]

lemma kernel_apply (x y : X) : kernel H x y = (kerFun H x).adjoint ∘L kerFun H y := by
  simp [kerFun, kernel]

variable {H} in
/-- Point evaluation `f ↦ f x` is the adjoint of the kernel function `kerFun H x`. -/
@[simp]
lemma adjoint_kerFun (x : X) (f : H) : (kerFun H x).adjoint f = f x := by
  simp [kerFun]

variable {H} in
/-- The "reproducing" property of the kernel functions, left version. -/
@[simp]
lemma kerFun_inner (x : X) (v : V) (f : H) : ⟪kerFun H x v, f⟫_𝕜 = ⟪v, f x⟫_𝕜 := by
  simp [kerFun, ← adjoint_inner_right]

variable {H} in
/-- The "reproducing" property of the kernel functions, right version. -/
@[simp]
lemma inner_kerFun (x : X) (v : V) (f : H) : ⟪f, kerFun H x v⟫_𝕜 = ⟪f x, v⟫_𝕜 := by
  simp [kerFun, ← adjoint_inner_left]

/-- The "reproducing" property of the kernel. -/
lemma kernel_inner (x y : X) (v w : V) :
    ⟪kernel H x y v, w⟫_𝕜 = ⟪kerFun H y v, kerFun H x w⟫_𝕜 := by
  simp [← adjoint_inner_left]

lemma norm_kernel_eq_norm_kerFun_sq (x) : ‖kernel H x x‖ = ‖kerFun H x‖ ^ 2 := by
  rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, kernel_apply]

lemma norm_kerFun_eq_sqrt_norm_kernel (x) : ‖kerFun H x‖ = √‖kernel H x x‖ := by
  rw [norm_kernel_eq_norm_kerFun_sq, Real.sqrt_sq (norm_nonneg _)]

lemma norm_kerFun_sub_kerFun_sq (x y : X) :
    ‖kerFun H x - kerFun H y‖ ^ 2 =
      ‖kernel H x x - kernel H y x - kernel H x y + kernel H y y‖ := by
  simp [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, ← kernel_apply, ← sub_add]

lemma norm_kerFun_sub_kerFun (x y : X) :
    ‖kerFun H x - kerFun H y‖ = √‖kernel H x x - kernel H y x - kernel H x y + kernel H y y‖ := by
  rw [← norm_kerFun_sub_kerFun_sq, Real.sqrt_sq (norm_nonneg _)]

lemma norm_kernel_le (x y) : ‖kernel H x y‖ ≤ √‖kernel H x x‖ * √‖kernel H y y‖ := by
  grw [kernel_apply, opNorm_comp_le]
  simp [norm_kerFun_eq_sqrt_norm_kernel]

lemma norm_kernel_sq_le (x y) : ‖kernel H x y‖ ^ 2 ≤ ‖kernel H x x‖ * ‖kernel H y y‖ := by
  grw [norm_kernel_le]; simp [mul_pow]

section continuous

variable [TopologicalSpace X]

theorem continuous_kernel_tfae : List.TFAE [
    Continuous (fun p : X × X => kernel H p.1 p.2),
    Continuous (kerFun H),
    Continuous (fun x : X => eval H x)] := by
  tfae_have 1 → 2 := fun _ ↦ continuous_iff_continuousAt.mpr fun x ↦ by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_kerFun_sub_kerFun] using ContinuousAt.tendsto (x := x)
      (f := fun e ↦ √‖kernel H e e - kernel H x e - kernel H e x + kernel H x x‖) (by fun_prop)
  tfae_have 2 → 3 := fun _ ↦ by
    simp_rw +singlePass [← adjoint_adjoint (eval H _), ← kerFun_eq_adjoint_eval]
    fun_prop
  tfae_have 3 → 1 := fun _ ↦ by
    simp_rw [kernel_apply, kerFun_eq_adjoint_eval]
    fun_prop
  tfae_finish

theorem continuous_kernel_iff_continuous_kerFun :
    Continuous (fun p : X × X => kernel H p.1 p.2) ↔ Continuous (kerFun H) :=
  (continuous_kernel_tfae H).out 1 2

theorem continuous_eval_iff_continuous_kerFun :
    Continuous (fun x : X => eval H x) ↔ Continuous (kerFun H) :=
  (continuous_kernel_tfae H).out 3 2

theorem continuous_kernel_iff_continuous_eval :
    Continuous (fun p : X × X => kernel H p.1 p.2) ↔ Continuous (fun x : X => eval H x) :=
  (continuous_kernel_tfae H).out 1 3

variable {H} in
theorem continuous_of_continuous_kernel (h : Continuous (fun p : X × X => kernel H p.1 p.2))
    (f : H) : Continuous f :=
  Continuous.clm_apply ((continuous_kernel_iff_continuous_eval H).mp h) continuous_const

end continuous

variable {H} in
/-- The evaluation of an element `f` of a reproducing kernel Hilbert space at a point `x` is
bounded by `‖f‖` times the square root of the kernel diagonal `‖kernel H x x‖` at `x`. -/
lemma norm_apply_le (f : H) (x : X) : ‖f x‖ ≤ ‖f‖ * √‖kernel H x x‖ := by
  grw [← adjoint_kerFun, le_opNorm, norm_map, norm_kerFun_eq_sqrt_norm_kernel, mul_comm]

variable {H} in
/-- If the kernel functions are uniformly bounded on a set `s` (`‖kerFun H x‖ ≤ C` for `x ∈ s`),
then convergence in `H`-norm implies uniform convergence of the underlying functions on `s`. -/
theorem tendstoUniformlyOn_of_norm_kerFun_le {C : ℝ} {s : Set X}
    (hC : ∀ x ∈ s, ‖kerFun H x‖ ≤ C)
    {ι : Type*} {l : Filter ι} {F : ι → H} {f : H} (h : Tendsto F l (𝓝 f)) :
    TendstoUniformlyOn (fun n => ⇑(F n)) (⇑f) l s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp h).mul_const C
  rw [zero_mul] at hnorm
  filter_upwards [hnorm.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_eq_norm', ← Pi.sub_apply, ← coe_sub]
  grw [norm_apply_le, ← norm_kerFun_eq_sqrt_norm_kernel, hC x hx, hn]

variable {H} in
/-- If the kernel functions are uniformly bounded (`‖kerFun H x‖ ≤ C` for all `x`), then
convergence in `H`-norm implies uniform convergence of the underlying functions. -/
theorem tendstoUniformly_of_norm_kerFun_le {C : ℝ} (hC : ∀ x, ‖kerFun H x‖ ≤ C)
    {ι : Type*} {l : Filter ι} {F : ι → H} {f : H} (h : Tendsto F l (𝓝 f)) :
    TendstoUniformly (fun n => ⇑(F n)) (⇑f) l := by
  rw [← tendstoUniformlyOn_univ]
  exact tendstoUniformlyOn_of_norm_kerFun_le (fun x _ => hC x) h

/-- The span of the kernel functions is dense. -/
theorem kerFun_dense : topologicalClosure (span 𝕜 {kerFun H x v | (x) (v)}) = ⊤ := by
  refine (orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun f fin ↦ DFunLike.ext f 0 ?_))
  refine fun x ↦ ext_inner_left 𝕜 fun v ↦ ?_
  simp only [← kerFun_inner, coe_zero, Pi.zero_apply, inner_zero_right]
  refine inner_right_of_mem_orthogonal (subset_closure ?_) fin
  simp [mem_span_of_mem]

variable {H} in
/-- An element of `H` orthogonal to the kernel sections `kerFun H (x i) v` at the data points
`x i` vanishes at every data point. -/
lemma apply_eq_zero_of_mem_orthogonal_span_kerFun {ι : Type*} {x : ι → X} {f : H}
    (hf : f ∈ (span 𝕜 (Set.range fun iv : ι × V ↦ kerFun H (x iv.1) iv.2))ᗮ) (i : ι) :
    f (x i) = 0 :=
  inner_self_eq_zero.mp <| by
    rw [← kerFun_inner (x i) _ f]
    exact inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self (i, f (x i)))) hf

variable {H} in
/-- **Representer theorem** (generalized / Schölkopf–Herbrich–Smola, vector-valued form).
For data points `x i`, an objective `L` that
sees `f` only through its values `(f (x i))ᵢ`, and a regularizer `Ω` that is strictly increasing
on `[0, ∞)`, every minimizer of `f ↦ L (f ∘ x) + Ω ‖f‖` over the reproducing kernel Hilbert
space `H` lies in the closed span of the kernel sections `kerFun H (x i)`. -/
theorem mem_topologicalClosure_span_kerFun {ι : Type*} (x : ι → X) (L : (ι → V) → ℝ)
    (Ω : ℝ → ℝ) (hΩ : StrictMonoOn Ω (Set.Ici 0)) (f : H)
    (hf : ∀ p : H, L (fun i ↦ f (x i)) + Ω ‖f‖ ≤ L (fun i ↦ p (x i)) + Ω ‖p‖) :
    f ∈ (span 𝕜 (Set.range fun iv : ι × V ↦ kerFun H (x iv.1) iv.2)).topologicalClosure := by
  set K := (span 𝕜 (Set.range fun iv : ι × V ↦ kerFun H (x iv.1) iv.2)).topologicalClosure
  -- `f` and its star-projection onto `K` agree on the points `x i`.
  have heval : (fun i ↦ f (x i)) = fun i ↦ K.starProjection f (x i) := by
    rw [funext_iff]
    simpa [sub_eq_zero] using apply_eq_zero_of_mem_orthogonal_span_kerFun <|
      orthogonal_le (le_topologicalClosure _) (K.sub_starProjection_mem_orthogonal f)
  -- by minimality `‖f‖ ≤ ‖K.starProjection f‖` and hence `f ∈ K`
  rw [K.mem_iff_norm_starProjection f]
  apply le_antisymm (K.norm_starProjection_apply_le f)
  rw [← hΩ.le_iff_le (norm_nonneg _) (norm_nonneg _)]
  simpa [← heval] using hf (K.starProjection f)

lemma isHermitian_kernel : (kernel H).IsHermitian := by
  ext
  refine ext_inner_right 𝕜 fun w ↦ ?_
  simp only [Matrix.conjTranspose_apply, star, adjoint_inner_left,
    ← inner_conj_symm _ (kernel H _ _ _), kernel_inner, inner_conj_symm]

open scoped ComplexOrder in
/-- The kernel is a positive semidefinite matrix. -/
theorem posSemidef_kernel : (kernel H).PosSemidef := by
  refine ⟨isHermitian_kernel H, fun s ↦ (ContinuousLinearMap.isPositive_iff' _).2 ⟨?_, fun v ↦ ?_⟩⟩
  · rw [IsSelfAdjoint, sub_zero, star_finsuppSum, Finsupp.sum_comm]
    simp [← mul_assoc, (isHermitian_kernel H).apply]
  · simp [Finsupp.sum_apply'', Finsupp.sum_inner, star, adjoint_inner_left,
      kernel_inner, -inner_kerFun, -kerFun_inner]
    simp [← Finsupp.sum_inner, ← Finsupp.inner_sum, -kerFun_inner, -inner_kerFun]

instance : Fact (kernel H).PosSemidef := ⟨posSemidef_kernel H⟩

/-!
## Construction of RKHS from kernel
-/

variable {H} {K : Matrix X X (V →L[𝕜] V)}

private lemma isSelfAdjoint_finsuppSum (h : K.IsHermitian) (f : X →₀ V →L[𝕜] V) :
    IsSelfAdjoint (f.sum fun i xi ↦ f.sum fun j xj ↦ star xi * K i j * xj) := by
  simp only [mul_assoc, isSelfAdjoint_iff, star_finsuppSum, Pi.star_apply, star_mul, h.apply,
    star_star]
  rw [Finsupp.sum_comm]

theorem posSemidef_tfae : List.TFAE [K.PosSemidef, K.IsHermitian ∧ ∀ (f : X × V →₀ 𝕜),
    0 ≤ RCLike.re (f.sum fun xv z ↦ f.sum fun xv' w ↦ conj z * w * ⟪K xv'.1 xv.1 xv.2, xv'.2⟫_𝕜),
    K.IsHermitian ∧ ∀ (vv : X →₀ V),
    0 ≤ RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪K x' x w, w'⟫_𝕜)] := by
  have {h p1 p2 p3 : Prop} (htfae : h → List.TFAE [p1, p2, p3]) :
      List.TFAE [h ∧ p1, h ∧ p2, h ∧ p3] := by
    tfae_have 1 → 2 := fun ⟨h, t⟩ ↦ ⟨h, ((htfae h).out 1 2).mp t⟩
    tfae_have 2 → 3 := fun ⟨h, t⟩ ↦ ⟨h, ((htfae h).out 2 3).mp t⟩
    tfae_have 3 → 1 := fun ⟨h, t⟩ ↦ ⟨h, ((htfae h).out 3 1).mp t⟩
    tfae_finish
  refine this fun hHerm ↦ ?_
  simp only [nonneg_iff_isPositive, isPositive_def', isSelfAdjoint_finsuppSum hHerm,
    reApplyInnerSelf_apply, true_and]
  simp only [star_eq_adjoint, zero_apply, add_apply, implies_true, Finsupp.sum_apply'',
    FunLike.coe_mul_eq_comp, Function.comp_apply, Finsupp.sum_inner, adjoint_inner_left]
  -- FIXME: nontriviality should work here
  refine (subsingleton_or_nontrivial V).elim (fun h ↦ ?_) fun _ ↦ ?_
  · have : ∀ v : V, v = 0 := fun v ↦ Subsingleton.elim v 0
    simp [this]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  tfae_have 1 → 2 := fun h ff ↦ by
    rw [Finsupp.sum_comm]
    convert h (ff.sum fun xv z ↦ .single xv.1 ((z / ‖v‖ ^ 2) • (innerSL 𝕜 v).smulRight xv.2)) v
    simp [Finsupp.sum_sum_index, inner_add_right, inner_add_left, ← smul_assoc, hv]
    simp [inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm]
  tfae_have 2 → 3 := fun h vv ↦ by
    simpa [add_mul, Finsupp.sum_sum_index] using (h (vv.sum fun x v ↦ .single ⟨x, v⟩ 1))
  tfae_have 3 → 1 := fun h ff v ↦ by
    rw [Finsupp.sum_comm]
    simpa [Finsupp.sum_sum_index, inner_add_right, inner_add_left] using
      h (ff.sum fun x T ↦ .single x (T v))
  tfae_finish

theorem posSemidef_iff_re_sum_kernel :
    K.PosSemidef ↔ K.IsHermitian ∧ ∀ (f : X × V →₀ 𝕜),
      0 ≤ RCLike.re
        (f.sum fun xv z ↦ f.sum fun xv' w ↦ conj z * w * ⟪K xv'.1 xv.1 xv.2, xv'.2⟫_𝕜) :=
  posSemidef_tfae.out 1 2

theorem posSemidef_iff_re_sum_kernel' :
    K.PosSemidef ↔ K.IsHermitian ∧ ∀ (vv : X →₀ V),
      0 ≤ RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪K x' x w, w'⟫_𝕜) :=
  posSemidef_tfae.out 1 3

theorem _root_.Matrix.PosSemidef.re_sum_kernel (h : K.PosSemidef) (f : X × V →₀ 𝕜) :
    0 ≤ RCLike.re (f.sum fun xv z ↦ f.sum fun xv' w ↦ conj z * w * ⟪K xv'.1 xv.1 xv.2, xv'.2⟫_𝕜) :=
  (posSemidef_iff_re_sum_kernel.mp h).2 f

theorem _root_.Matrix.PosSemidef.re_sum_kernel' (h : K.PosSemidef) (vv : X →₀ V) :
    0 ≤ RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪K x' x w, w'⟫_𝕜) :=
  (posSemidef_iff_re_sum_kernel'.mp h).2 vv

set_option linter.unusedVariables false in
/-- Auxiliary construction for `OfKernel`. TODO: Privatize -/
@[nolint unusedArguments]
abbrev H₀ (K : Matrix X X (V →L[𝕜] V)) := X × V →₀ 𝕜

variable [Fact K.PosSemidef]

instance instPreInnerProductSpaceCoreH₀ : PreInnerProductSpace.Core 𝕜 (H₀ K) where
  inner f g := f.sum fun ⟨y, u⟩ z ↦ g.sum fun ⟨x, v⟩ w ↦ star z * w * ⟪K x y u, v⟫_𝕜
  conj_inner_symm f g := by
    rw [Finsupp.sum_comm]
    simp only [map_finsuppSum]
    congr! 6
    rw [← (Fact.out : K.PosSemidef).isHermitian.apply]
    simp [star, adjoint_inner_right, mul_comm]
  add_left _ _ _ := by
    rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left _ _ _ := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]
  re_inner_nonneg := (Fact.out : K.PosSemidef).re_sum_kernel

instance instSeminormedAddCommGroupH₀ : SeminormedAddCommGroup (H₀ K) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := 𝕜)

instance instInnerProductSpaceH₀ : InnerProductSpace 𝕜 (H₀ K) := .ofCore _

private lemma inner_H₀_def (f g : H₀ K) :
    ⟪f, g⟫_𝕜 = f.sum fun ⟨y, u⟩ z ↦ g.sum fun ⟨x, v⟩ w ↦ star z * w * ⟪K x y u, v⟫_𝕜 := rfl

variable (K) in
/-- The reproducing kernel Hilbert space generated by a positive semidefinite matrix.
TODO: Make nonexposed def once deriving is fixed. See
https://leanprover.zulipchat.com/#narrow/channel/113488-general/topic/backward.2EisDefEq.2ErespectTransparency/near/578850754 -/
abbrev OfKernel := UniformSpace.Completion (H₀ K)
--deriving SeminormedAddCommGroup, InnerProductSpace 𝕜, CompleteSpace

namespace OfKernel

private abbrev kerFunAux (x : X) : V →ₗ[𝕜] UniformSpace.Completion (H₀ K) where
  toFun v := .coe' (.single ⟨x, v⟩ 1)
  map_add' _ _ := by
    refine UniformSpace.Completion.denseRange_coe.eq_of_inner_left 𝕜 fun f ↦ ?_
    simp [inner_add_left, inner_H₀_def, ← Finsupp.sum_add, ← mul_add]
  map_smul' _ _ := by
    refine UniformSpace.Completion.denseRange_coe.eq_of_inner_left 𝕜 fun f ↦ ?_
    simp [inner_smul_left, inner_H₀_def, Finsupp.mul_sum, ← mul_assoc, mul_comm]

variable (K) in
/-- Explicit description of the kernel functions of `OfKernel K`.
This is marked as private because it equals `RKHS.kerFun`. However, it must be defined separately
since the `RKHS.kerFun` spelling depends on the `RKHS (OfKernel K)` instance, which itself
depends on `OfKernel.kerFun`. -/
private abbrev kerFun (x : X) :
    V →L[𝕜] UniformSpace.Completion (H₀ K) := (kerFunAux x).mkContinuous √‖K x x‖ fun v ↦ by
  refine (sq_le_sq₀ (by simp) (by simp [mul_nonneg])).mp ?_
  simp only [LinearMap.coe_mk, AddHom.coe_mk, UniformSpace.Completion.norm_coe,
    ← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_self_re_eq_norm]
  simp only [inner_H₀_def, RCLike.star_def, mul_zero, zero_mul,
    Finsupp.sum_single_index, mul_one, map_zero, map_one, one_mul]
  calc
    _ ≤ ‖K x x v‖ * ‖v‖ := by simp [norm_inner_le_norm]
    _ ≤ ‖K x x‖ * ‖v‖ * ‖v‖ := by simp [mul_le_mul_of_nonneg_right, le_opNorm]
    _ ≤ _ := by simp [mul_pow, mul_assoc, ← sq]

@[no_expose]
instance instRKHS : RKHS 𝕜 (OfKernel K) X V where
  coeCLM := .pi fun x ↦ (OfKernel.kerFun K x).adjoint
  coeCLM_injective := by
    refine (injective_iff_map_eq_zero _).mpr fun f h ↦ ?_
    refine UniformSpace.Completion.denseRange_coe.eq_zero_of_inner_right 𝕜 fun ff ↦ ?_
    induction ff using Finsupp.induction with
    | zero =>
      have : @UniformSpace.Completion.coe' (H₀ K) PseudoMetricSpace.toUniformSpace 0 = 0 := rfl
      simp [this]
    | single_add i a =>
    simp only [UniformSpace.Completion.coe_add, inner_add_left, *, add_zero]
    rw [← UniformSpace.Completion.coe_toComplL (S := 𝕜)]
    have := (ext_iff_inner_left 𝕜).mp congr($h i.1) i.2
    have := by simpa [OfKernel.kerFun, adjoint_inner_right] using this
    rw [← mul_zero (conj a), ← this, ← inner_smul_left]
    refine (ext_iff_inner_right 𝕜).mp ?_ f
    simp [← UniformSpace.Completion.coe_toComplL (S := 𝕜),
      ← map_smul, -SeparationQuotient.mkCLM_apply, -UniformSpace.Completion.coe_toComplL]

/-- The kernel of the reproducing kernel Hilbert space generated by a positive semidefinite matrix
is the original positive semidefinite matrix.
-/
@[simp]
theorem kernel_ofKernel : kernel (OfKernel K) = K := by
  ext x y v
  refine ext_inner_right 𝕜 fun w ↦ ?_
  simp [kernel, eval, adjoint_inner_left, -inner_kerFun, -kerFun_inner,
    coeCLM, OfKernel.kerFun, inner_H₀_def, RKHS.kerFun]

section Equiv

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']
variable [RKHS 𝕜 H' X V]

variable (H) in
/-- Helper function that maps the kernel functions of `H` into the RKHS `H'` isometrically. -/
private def toH' (h : kernel H = kernel H') : H₀ (kernel H) →ₗᵢ[𝕜] H' where
  toLinearMap := Finsupp.linearCombination 𝕜 fun (xv : X × V) => RKHS.kerFun H' xv.1 xv.2
  norm_map' f := by
    simp_rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), inner_H₀_def, Finsupp.linearCombination_apply,
      Finsupp.sum, sum_inner, inner_sum, h, inner_smul_left, inner_smul_right, kernel_inner,
      mul_assoc]
    simp

private def equivAux (h : kernel H = kernel H') : OfKernel (kernel H) ≃ₗᵢ[𝕜] H' :=
  .ofSurjective (toH' H h).fromCompletion <| by
    have h_sub : Set.range (toH' H h) ⊆ Set.range ⇑(toH' H h).fromCompletion := by
      rintro _ ⟨f, rfl⟩
      exact ⟨f, UniformSpace.Completion.extension_coe (toH' H h).isometry.uniformContinuous f⟩
    have h_dense : Dense (Set.range (toH' H h)) := by
      convert dense_iff_topologicalClosure_eq_top.mpr (kerFun_dense H')
      simp only [LinearIsometry.coe_mk, toH', ← LinearMap.coe_range,
        Finsupp.range_linearCombination, SetLike.coe_set_eq]
      congr! 1
      aesop
    rw [← Set.range_eq_univ,
      ← (toH' H h).fromCompletion.isometry.isClosedEmbedding.isClosed_range.closure_eq,
      (h_dense.mono h_sub).closure_eq]

end Equiv

end OfKernel

section Equiv

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']
variable [RKHS 𝕜 H' X V]

private lemma toH'_apply_single (h : kernel H = kernel H') (x : X) (v : V) :
    (OfKernel.toH' H h) (Finsupp.single (x, v) 1) = kerFun H' x v := by
  simp [OfKernel.toH']

private lemma equivAux_apply_coe (h : kernel H = kernel H') (x₀ : H₀ (kernel H)) :
    OfKernel.equivAux h x₀ = OfKernel.toH' H h x₀ := by
  simpa [OfKernel.equivAux]
    using UniformSpace.Completion.extension_coe (OfKernel.toH' H h).isometry.uniformContinuous _

/-- If the two RKHS have the same kernel, then they are isometrically isomorphic. -/
def equiv (h : kernel H = kernel H') : H ≃ₗᵢ[𝕜] H' :=
  (OfKernel.equivAux rfl).symm.trans (OfKernel.equivAux h)

theorem equiv_kerFun (h : kernel H = kernel H') (x : X) (v : V) :
    equiv h (kerFun H x v) = kerFun H' x v := by
  apply (OfKernel.equivAux h).symm.injective
  simp only [equiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← toH'_apply_single h, ← toH'_apply_single rfl, ← equivAux_apply_coe, ← equivAux_apply_coe]
  simp

/-- If the two RKHS have the same kernel, then the functions in the RKHSs agree as functions on
`X → V`. -/
@[simp]
theorem coe_equiv (h : kernel H = kernel H') (f : H) : ⇑(equiv h f) = f := by
  ext
  refine ext_inner_left 𝕜 fun v ↦ ?_
  simp_rw [← kerFun_inner, ← LinearIsometryEquiv.inner_map_map (equiv h), equiv_kerFun]

end Equiv

section RKHSSubmodule

variable (H₀ : Submodule 𝕜 H) [CompleteSpace H₀]

instance instRKHSSubmodule : RKHS 𝕜 H₀ X V where
  coeCLM := (coeCLM 𝕜).comp H₀.subtypeL
  coeCLM_injective := coeCLM_injective.comp H₀.subtype_injective

-- Keep this lemma out of `simp` because its discrimination-tree key
-- `@DFunLike.coe _ _ _ _ _.1` is too general.
-- It may be possible to add `@[simp]` if https://github.com/leanprover/lean4/pull/8883 is merged.
omit [CompleteSpace H] [CompleteSpace V] [CompleteSpace H₀] in
lemma coe_subtypeVal (f : H₀) : ⇑(f : H) = f := rfl

@[deprecated (since := "2026-11-26")] alias coe_coe := coe_subtypeVal

lemma kerFun_submodule (x : X) :
    kerFun H₀ x = H₀.orthogonalProjectionOnto.comp (kerFun H x) := by
  ext1
  refine ext_inner_right 𝕜 fun v ↦ ?_
  simp [coe_subtypeVal]

lemma kernel_submodule (x y : X) :
    kernel H₀ x y = (kerFun H x).adjoint ∘L (H₀.starProjection.comp (kerFun H y)) := by
  ext
  refine ext_inner_right 𝕜 ?_
  simp [kernel_apply, kerFun_submodule, Submodule.adjoint_orthogonalProjectionOnto]

lemma kernel_orthogonal : kernel H₀ᗮ = kernel H - kernel H₀ := by
  ext
  simp [kernel_submodule]

end RKHSSubmodule

section outerKernel

variable (𝕜) in
/-- The kernel generated from a function `f : X → V` with the rank-one operators
`⟪f y, ·⟫ • f x` as its entries. -/
def outerKernel (f : X → V) : Matrix X X (V →L[𝕜] V) :=
  .of fun x y ↦ rankOne 𝕜 (f x) (f y)

omit [CompleteSpace V] in
variable (𝕜) in
lemma outerKernel_def (f : X → V) : outerKernel 𝕜 f = .of fun x y ↦ rankOne 𝕜 (f x) (f y) := by rfl

omit [CompleteSpace V] in
variable (𝕜) in
@[simp]
lemma outerKernel_apply (f : X → V) (x y) :
    outerKernel 𝕜 f x y = rankOne 𝕜 (f x) (f y) := by
  rfl

omit [CompleteSpace V] in
@[simp]
lemma outerKernel_zero : outerKernel 𝕜 (0 : X → V) = 0 := by
  ext
  simp

omit [CompleteSpace V] in
variable (𝕜) in
lemma outerKernel_inner (f : X → V) (x y : X) (u v : V) :
    ⟪outerKernel 𝕜 f x y u, v⟫_𝕜 = conj ⟪f y, u⟫_𝕜 * ⟪f x, v⟫_𝕜 := by
  simp [inner_smul_left]

omit [CompleteSpace V] in
variable (𝕜) in
lemma inner_outerKernel (f : X → V) (x y : X) (u v : V) :
    ⟪u, outerKernel 𝕜 f x y v⟫_𝕜 = conj ⟪v, f y⟫_𝕜 * ⟪u, f x⟫_𝕜 := by
  simp [inner_smul_right]

/-- For any Hilbert basis `b` of the RKHS `H`, the reproducing kernel applied to a vector `v` is
equal to the sum of the outer kernels `outerKernel 𝕜 (b i)` of the basis elements applied to `v`,
i.e. `kernel H x y v = ∑ i, ⟪b i y, v⟫ • b i x`.

The sum converges only pointwise in general, not in operator norm. -/
theorem hasSum_outerKernel_apply {ι : Type*} (b : HilbertBasis ι 𝕜 H) (x y : X) (v : V) :
    HasSum (fun i ↦ outerKernel 𝕜 (b i) x y v) (kernel H x y v) := by
  simpa [HilbertBasis.repr_apply_apply] using (b.hasSum_repr (kerFun H y v)).mapL (eval H x)

theorem summable_outerKernel_apply {ι : Type*} (b : HilbertBasis ι 𝕜 H) (x y : X) (v : V) :
    Summable (fun i ↦ outerKernel 𝕜 (b i) x y v) :=
  (hasSum_outerKernel_apply b x y v).summable

theorem tsum_outerKernel_apply {ι : Type*} (b : HilbertBasis ι 𝕜 H) (x y : X) (v : V) :
    ∑' i, outerKernel 𝕜 (b i) x y v = kernel H x y v :=
  (hasSum_outerKernel_apply b x y v).tsum_eq

/-- For a finite orthonormal basis `b` of `H`, the reproducing kernel is equal to the sum of the
outer kernels `outerKernel 𝕜 (b i)` of the basis elements. -/
theorem sum_outerKernel {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 H) :
    ∑ i, outerKernel 𝕜 (b i) = kernel H := by
  ext x y v
  simpa using tsum_outerKernel_apply b.toHilbertBasis x y v

variable (𝕜) in
lemma posSemidef_outerKernel (f : X → V) : (outerKernel 𝕜 f).PosSemidef := by
  rw [posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun x ↦ ?_⟩
  · ext
    simp [star_eq_adjoint, adjoint_rankOne]
  · simp [inner_smul_left, ← Finsupp.mul_sum, ← Finsupp.sum_mul,
      ← map_finsuppSum, RCLike.conj_mul, -inner_conj_symm]

instance (f : X → V) : Fact (outerKernel 𝕜 f).PosSemidef := by
  simp [fact_iff, posSemidef_outerKernel 𝕜 f]

lemma kernel_span_singleton (f : H) :
    kernel (𝕜 ∙ f) = (‖f‖⁻¹ : 𝕜) ^ 2 • outerKernel 𝕜 f := by
  ext
  simp [kernel_submodule, starProjection_singleton, division_def, smul_smul, mul_comm]

open ComplexOrder in
theorem posSemidef_norm_sq_smul_kernel_sub_outerKernel (f : OfKernel K) :
    ((‖f‖ : 𝕜) ^ 2 • K - outerKernel 𝕜 f).PosSemidef := by
  by_cases hf : f = 0
  · simp [hf, Matrix.PosSemidef.zero]
  have hp : (‖f‖ ^ 2 : 𝕜) ≠ 0 := by simpa
  rw [← smul_inv_smul₀ hp (outerKernel 𝕜 f), ← smul_sub]
  refine Matrix.PosSemidef.smul ?_ (by simp)
  simpa [kernel_span_singleton, kernel_orthogonal] using posSemidef_kernel (𝕜 ∙ f)ᗮ

end outerKernel

section toSubmodule

variable (K) in
/-- The submodule of `X→V` by embedding `OfKernel K` into `X→V`. -/
def toSubmodule : Submodule 𝕜 (X → V) := (coeCLM 𝕜 (H := OfKernel K)).range

lemma kerFun_OfKernel_apply_eq_toComplL_single (x : X) (v : V) :
    kerFun (OfKernel K) x v = UniformSpace.Completion.toComplL (S:=𝕜) (.single ⟨x, v⟩ 1) := by
  refine ext_inner_right 𝕜 fun f ↦ ?_
  rw [kerFun_inner]
  change ⟪v, (OfKernel.kerFun K x).adjoint f⟫_𝕜 = _
  rw [adjoint_inner_right]
  rfl

lemma mem_toSubmodule_outerKernel (f : X → V) : f ∈ toSubmodule (outerKernel 𝕜 f) := by
  by_cases hf : f = (0 : X → V)
  · simp [hf, zero_mem]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  use (1 / (‖f x‖ : 𝕜) ^ 2) • (kerFun (OfKernel (outerKernel 𝕜 f)) x) (f x)
  ext
  have : (‖f x‖ ^ 2 : 𝕜) ≠ 0 := by simpa
  simp [inv_smul_smul₀ this]

lemma mem_toSubmodule (f : X → V) {c : ℝ}
    (hc : ((c : 𝕜) ^ 2 • K - outerKernel 𝕜 f).PosSemidef) : f ∈ toSubmodule K := by
  let L' : (H₀ K) →ₗ[𝕜] 𝕜 := Finsupp.linearCombination 𝕜 (fun xv => ⟪f xv.1, xv.2⟫_𝕜)
  let L : (H₀ K) →L[𝕜] 𝕜 := L'.mkContinuous ‖c‖ (by
    intro φ
    apply (sq_le_sq₀ (norm_nonneg (L' φ)) (mul_nonneg (norm_nonneg c) (norm_nonneg φ))).mp
    rw [← sub_nonneg]
    calc
      (‖c‖ * ‖φ‖) ^ 2 - ‖L' φ‖ ^ 2 = RCLike.re (↑(‖c‖ ^ 2) * ⟪φ, φ⟫_𝕜 - ⟪L' φ, L' φ⟫_𝕜) := by
        rw [mul_pow, Core.norm_eq_sqrt_re_inner φ, InnerProductSpace.norm_sq_eq_re_inner (𝕜:=𝕜)
          (L' φ), Real.sq_sqrt (Core.inner_self_nonneg), ← RCLike.re_ofReal_mul, ← map_sub]
      _ = RCLike.re (↑(‖c‖ ^ 2) * ∑ x ∈ φ.support, ∑ x_1 ∈ φ.support, star (φ x) * φ x_1 *
          ⟪(K x_1.1 x.1) x.2, x_1.2⟫_𝕜 - ∑ x ∈ φ.support, ∑ x_1 ∈ φ.support,
          (starRingEnd 𝕜) (φ x) * (φ x_1 * ⟪⟪f x.1, x.2⟫_𝕜, ⟪f x_1.1, x_1.2⟫_𝕜⟫_𝕜)) := by
        simp_rw [L', inner_H₀_def, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
          inner_sum, inner_smul_left, inner_smul_right]
      _ = RCLike.re (∑ x ∈ φ.support, ∑ x_1 ∈ φ.support, (starRingEnd 𝕜) (φ x) * φ x_1 *
          ⟪(c:𝕜) ^ 2 • (K x_1.1 x.1) x.2 - ⟪f x.1, x.2⟫_𝕜 • f x_1.1, x_1.2⟫_𝕜) := by
        have : starRingEnd 𝕜 ((c:𝕜)^2) = ↑(‖c‖ ^ 2) := by simp
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, inner_sub_left, inner_smul_left, this,
          RCLike.inner_apply', ← starRingEnd_apply]
        ring_nf
      _ ≥ 0 := by
        rw [posSemidef_iff_re_sum_kernel] at hc
        exact hc.2 φ
  )
  let ι : H₀ K →L[𝕜] OfKernel K := UniformSpace.Completion.toComplL
  refine ⟨(InnerProductSpace.toDual 𝕜 (OfKernel K)).symm (L.extend ι), ?_⟩
  ext x
  apply ext_inner_right 𝕜 fun v ↦ ?_
  rw [ContinuousLinearMap.coe_coe, coeCLM_apply, ← inner_kerFun, toDual_symm_apply,
    kerFun_OfKernel_apply_eq_toComplL_single, extend_eq L UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe (H₀ K)) _]
  simp [L,L']

theorem mem_toSubmodule_iff (f : X → V) : f ∈ toSubmodule K ↔
    ∃ (c : ℝ), 0 ≤ c ∧ ((c : 𝕜)^2 • K - outerKernel 𝕜 f).PosSemidef :=
  ⟨fun ⟨g, hg⟩ => ⟨‖g‖, norm_nonneg _, hg ▸ posSemidef_norm_sq_smul_kernel_sub_outerKernel g⟩,
   fun ⟨_, _, hc⟩ => mem_toSubmodule f hc⟩

theorem exists_OfKernel_eq {f : X → V} (hf : f ∈ toSubmodule K) : ∃ (f' : OfKernel K), ↑f' = f :=
  Set.mem_range.mp hf

end toSubmodule

end RKHS
