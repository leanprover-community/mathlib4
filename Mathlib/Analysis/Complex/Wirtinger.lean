/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Conformal

/-!
# Wirtinger derivatives

For a map `f : ℂ → E` into a complex normed space `E` the **Wirtinger derivatives** are the two
complex combinations of the directional real derivatives `(fderiv ℝ f z) 1` and
`(fderiv ℝ f z) I`:

* `Complex.wirtingerDeriv f z = (1 / 2) • ((fderiv ℝ f z) 1 - I • (fderiv ℝ f z) I)`
  (the holomorphic derivative `∂f/∂z`),
* `Complex.wirtingerDerivBar f z = (1 / 2) • ((fderiv ℝ f z) 1 + I • (fderiv ℝ f z) I)`
  (the antiholomorphic derivative `∂f/∂(conj z)`).

They are defined directly from the real Fréchet derivative `fderiv ℝ`, so they are total: at a
point where `f` is not real-differentiable both return the junk value `0`.

## Main results

* `Complex.differentiableAt_complex_iff_wirtingerDerivBar_eq_zero`: a real-differentiable `f` is
  complex-differentiable at `z` iff `wirtingerDerivBar f z = 0`, which is the Cauchy-Riemann
  equation `(fderiv ℝ f z) I = I • (fderiv ℝ f z) 1`. On an open set,
  `Complex.differentiableOn_complex_iff_wirtingerDerivBar_eq_zero`.
* `DifferentiableAt.wirtingerDeriv_eq_deriv`: where `f` is holomorphic the holomorphic Wirtinger
  derivative agrees with the ordinary complex derivative.
* `Complex.wirtingerDeriv_add`, `Complex.wirtingerDeriv_sub`, `Complex.wirtingerDeriv_neg`,
  `Complex.wirtingerDeriv_const_smul` and their `wirtingerDerivBar` versions: both Wirtinger
  derivatives are linear on real-differentiable functions.
* `Complex.wirtingerDeriv_star`, `Complex.wirtingerDerivBar_star`: when `E` has a `star`
  operation, taking `star` of `f` swaps the two derivatives and applies `star` to them, e.g.
  `wirtingerDeriv (star f) z = star (wirtingerDerivBar f z)`.
* `Complex.wirtingerDeriv_comp_conj`, `Complex.wirtingerDerivBar_comp_conj`: precomposing `f`
  with complex conjugation swaps the two derivatives, e.g.
  `wirtingerDeriv (f ∘ conj) z = wirtingerDerivBar f (conj z)`.
* `Complex.wirtingerDeriv_scomp`, `Complex.wirtingerDerivBar_scomp`: the Wirtinger chain rules
  for `g ∘ f` with `f : ℂ → ℂ` and `g : ℂ → E`, e.g.
  `wirtingerDeriv (g ∘ f) z = wirtingerDeriv f z • wirtingerDeriv g (f z) +
  conj (wirtingerDerivBar f z) • wirtingerDerivBar g (f z)`.
* `Complex.wirtingerDeriv_smul`, `Complex.wirtingerDerivBar_smul`: the Leibniz product rules for
  a scalar function times a vector function.

The results above hold for any complex normed space `E`. For complex-valued functions
`f : ℂ → ℂ` we also have:

* `Complex.wirtingerDeriv_id`, `Complex.wirtingerDerivBar_id`: the Wirtinger derivatives of the
  identity are `1` and `0`.
* `Complex.wirtingerDeriv_conj_comp`, `Complex.wirtingerDerivBar_conj_comp`: the `star` rules
  written with complex conjugation, e.g.
  `wirtingerDeriv (conj ∘ f) z = conj (wirtingerDerivBar f z)`.
* `Complex.wirtingerDeriv_conj`, `Complex.wirtingerDerivBar_conj`: the Wirtinger derivatives of
  complex conjugation are `0` and `1`.
* `Complex.wirtingerDeriv_mul`, `Complex.wirtingerDerivBar_mul`: the Leibniz product rules for
  two complex-valued functions.
* `Complex.wirtingerDeriv_comp`, `Complex.wirtingerDerivBar_comp`: the Wirtinger chain rules for
  `g ∘ f` with `f g : ℂ → ℂ`, e.g.
  `wirtingerDeriv (g ∘ f) z = wirtingerDeriv g (f z) * wirtingerDeriv f z +
  wirtingerDerivBar g (f z) * conj (wirtingerDerivBar f z)`.

These identities are the calculus in which the Beltrami equation
`wirtingerDerivBar f = μ * wirtingerDeriv f` and the Cauchy and Beurling transforms are written.

## Tags

Wirtinger derivative, Cauchy-Riemann equation, antiholomorphic, Beltrami equation
-/

@[expose] public section

open scoped ComplexConjugate

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section General

variable {f g : ℂ → E} {z : ℂ} {U : Set ℂ}

/-- The holomorphic Wirtinger derivative `∂f/∂z`, built from the real Fréchet derivative of `f`
in the directions `1` and `I`. -/
noncomputable def wirtingerDeriv (f : ℂ → E) (z : ℂ) : E :=
  (1 / 2 : ℂ) • ((fderiv ℝ f z) 1 - I • (fderiv ℝ f z) I)

/-- The antiholomorphic Wirtinger derivative `∂f/∂(conj z)`, built from the real Fréchet
derivative of `f` in the directions `1` and `I`. -/
noncomputable def wirtingerDerivBar (f : ℂ → E) (z : ℂ) : E :=
  (1 / 2 : ℂ) • ((fderiv ℝ f z) 1 + I • (fderiv ℝ f z) I)

/-- The Wirtinger decomposition of a real-linear map: every `L : ℂ →L[ℝ] E` acts as
`w ↦ w • a + conj w • b`, where `a = (1 / 2) • (L 1 - I • L I)` and
`b = (1 / 2) • (L 1 + I • L I)` are its Wirtinger coefficients. -/
theorem _root_.ContinuousLinearMap.apply_eq_smul_add_conj_smul (L : ℂ →L[ℝ] E) (w : ℂ) :
    L w = w • ((1 / 2 : ℂ) • (L 1 - I • L I)) + conj w • ((1 / 2 : ℂ) • (L 1 + I • L I)) := by
  have : L w = (w.re : ℂ) • L 1 + (w.im : ℂ) • L I := by
    rw [coe_smul, coe_smul, ← map_smul, ← map_smul, ← map_add, real_smul, real_smul, mul_one,
      re_add_im]
  conv_rhs => rw [← re_add_im w]
  rw [this]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  match_scalars <;> ring_nf; simp [I_sq]

/-- The real derivative of `f` at `z`, written in terms of the Wirtinger derivatives. -/
theorem fderiv_apply_eq_smul_wirtingerDeriv_add (f : ℂ → E) (z w : ℂ) :
    fderiv ℝ f z w = w • wirtingerDeriv f z + conj w • wirtingerDerivBar f z :=
  (fderiv ℝ f z).apply_eq_smul_add_conj_smul w

/-- The vanishing of the antiholomorphic Wirtinger derivative is exactly the Cauchy-Riemann
equation in the form `(fderiv ℝ f z) I = I • (fderiv ℝ f z) 1`. -/
theorem wirtingerDerivBar_eq_zero_iff_fderiv :
    wirtingerDerivBar f z = 0 ↔ (fderiv ℝ f z) I = I • (fderiv ℝ f z) 1 := by
  rw [wirtingerDerivBar, smul_eq_zero, or_iff_right (by norm_num)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  · rw [h, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]

/-- The holomorphic Wirtinger derivative of a constant function vanishes. -/
@[simp]
theorem wirtingerDeriv_const (z : ℂ) (c : E) : wirtingerDeriv (fun _ ↦ c) z = 0 := by
  simp [wirtingerDeriv]

/-- The antiholomorphic Wirtinger derivative of a constant function vanishes. -/
@[simp]
theorem wirtingerDerivBar_const (z : ℂ) (c : E) : wirtingerDerivBar (fun _ ↦ c) z = 0 := by
  simp [wirtingerDerivBar]

/-- `wirtingerDeriv` is additive on real-differentiable functions. -/
@[to_fun wirtingerDeriv_fun_add]
theorem wirtingerDeriv_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDeriv (f + g) z = wirtingerDeriv f z + wirtingerDeriv g z := by
  simp only [wirtingerDeriv, fderiv_add hf hg, add_apply]
  module

/-- `wirtingerDerivBar` is additive on real-differentiable functions. -/
@[to_fun wirtingerDerivBar_fun_add]
theorem wirtingerDerivBar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDerivBar (f + g) z = wirtingerDerivBar f z + wirtingerDerivBar g z := by
  simp only [wirtingerDerivBar, fderiv_add hf hg, add_apply]
  module

/-- `wirtingerDeriv` commutes with subtraction of real-differentiable functions. -/
@[to_fun wirtingerDeriv_fun_sub]
theorem wirtingerDeriv_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDeriv (f - g) z = wirtingerDeriv f z - wirtingerDeriv g z := by
  simp only [wirtingerDeriv, fderiv_sub hf hg, sub_apply]
  module

/-- `wirtingerDerivBar` commutes with subtraction of real-differentiable functions. -/
@[to_fun wirtingerDerivBar_fun_sub]
theorem wirtingerDerivBar_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDerivBar (f - g) z = wirtingerDerivBar f z - wirtingerDerivBar g z := by
  simp only [wirtingerDerivBar, fderiv_sub hf hg, sub_apply]
  module

/-- `wirtingerDeriv` commutes with negation. -/
@[to_fun wirtingerDeriv_fun_neg]
theorem wirtingerDeriv_neg (f : ℂ → E) (z : ℂ) : wirtingerDeriv (-f) z = -wirtingerDeriv f z := by
  simp only [wirtingerDeriv, fderiv_neg, neg_apply]
  module

/-- `wirtingerDerivBar` commutes with negation. -/
@[to_fun wirtingerDerivBar_fun_neg]
theorem wirtingerDerivBar_neg (f : ℂ → E) (z : ℂ) :
    wirtingerDerivBar (-f) z = -wirtingerDerivBar f z := by
  simp only [wirtingerDerivBar, fderiv_neg, neg_apply]
  module

/-- `wirtingerDeriv` commutes with multiplication by a constant. -/
@[to_fun wirtingerDeriv_fun_const_smul]
theorem wirtingerDeriv_const_smul {R : Type*} [Monoid R] [DistribMulAction R E]
    [SMulCommClass ℂ R E] [ContinuousConstSMul R E] (c : R) (hf : DifferentiableAt ℝ f z) :
    wirtingerDeriv (c • f) z = c • wirtingerDeriv f z := by
  simp only [wirtingerDeriv, fderiv_const_smul hf, smul_apply, smul_sub, smul_comm (_ : ℂ) c]

/-- `wirtingerDerivBar` commutes with multiplication by a constant. -/
@[to_fun wirtingerDerivBar_fun_const_smul]
theorem wirtingerDerivBar_const_smul {R : Type*} [Monoid R] [DistribMulAction R E]
    [SMulCommClass ℂ R E] [ContinuousConstSMul R E] (c : R) (hf : DifferentiableAt ℝ f z) :
    wirtingerDerivBar (c • f) z = c • wirtingerDerivBar f z := by
  simp only [wirtingerDerivBar, fderiv_const_smul hf, smul_apply, smul_add, smul_comm (_ : ℂ) c]

private theorem fderiv_star_apply [StarAddMonoid E] [StarModule ℂ E] [ContinuousStar E]
    (f : ℂ → E) (z v : ℂ) :
    fderiv ℝ (fun w ↦ star (f w)) z v = star (fderiv ℝ f z v) := by
  have heq : (fun w ↦ star (f w)) = ⇑(starL' ℝ : E ≃L[ℝ] E) ∘ f := rfl
  rw [heq, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, starL'_apply]

/-- Taking `star` swaps the Wirtinger derivatives:
`wirtingerDeriv (star f) z = star (wirtingerDerivBar f z)`. -/
@[to_fun wirtingerDeriv_fun_star]
theorem wirtingerDeriv_star [StarAddMonoid E] [StarModule ℂ E] [ContinuousStar E]
    (f : ℂ → E) (z : ℂ) : wirtingerDeriv (star f) z = star (wirtingerDerivBar f z) := by
  simp only [wirtingerDeriv, wirtingerDerivBar, Pi.star_def, fderiv_star_apply, star_smul,
    star_add, star_def, map_div₀, map_one, map_ofNat, conj_I, neg_smul, sub_eq_add_neg]

/-- Taking `star` swaps the Wirtinger derivatives:
`wirtingerDerivBar (star f) z = star (wirtingerDeriv f z)`. -/
@[to_fun wirtingerDerivBar_fun_star]
theorem wirtingerDerivBar_star [StarAddMonoid E] [StarModule ℂ E] [ContinuousStar E]
    (f : ℂ → E) (z : ℂ) : wirtingerDerivBar (star f) z = star (wirtingerDeriv f z) := by
  simp only [wirtingerDeriv, wirtingerDerivBar, Pi.star_def, fderiv_star_apply, star_smul,
    star_sub, star_def, map_div₀, map_one, map_ofNat, conj_I, neg_smul, sub_neg_eq_add]

/-- Precomposing with complex conjugation swaps the Wirtinger derivatives:
`wirtingerDeriv (f ∘ conj) z = wirtingerDerivBar f (conj z)`. -/
@[to_fun wirtingerDeriv_fun_comp_conj]
theorem wirtingerDeriv_comp_conj (f : ℂ → E) (z : ℂ) :
    wirtingerDeriv (f ∘ conj) z = wirtingerDerivBar f (conj z) := by
  have heq : f ∘ conj = f ∘ ⇑conjCLE := rfl
  simp only [wirtingerDeriv, wirtingerDerivBar, heq, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, conj_I,
    map_neg, smul_neg, sub_neg_eq_add]

/-- Precomposing with complex conjugation swaps the Wirtinger derivatives:
`wirtingerDerivBar (f ∘ conj) z = wirtingerDeriv f (conj z)`. -/
@[to_fun wirtingerDerivBar_fun_comp_conj]
theorem wirtingerDerivBar_comp_conj (f : ℂ → E) (z : ℂ) :
    wirtingerDerivBar (f ∘ conj) z = wirtingerDeriv f (conj z) := by
  have heq : f ∘ conj = f ∘ ⇑conjCLE := rfl
  simp only [wirtingerDeriv, wirtingerDerivBar, heq, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_one, conj_I,
    map_neg, smul_neg, sub_eq_add_neg]

/-- **Holomorphic characterization, pointwise.** A real-differentiable function is
complex-differentiable at `z` iff its antiholomorphic Wirtinger derivative vanishes there. -/
theorem differentiableAt_complex_iff_wirtingerDerivBar_eq_zero (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℂ f z ↔ wirtingerDerivBar f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right hf,
    ← wirtingerDerivBar_eq_zero_iff_fderiv]

/-- A complex-differentiable function has vanishing antiholomorphic Wirtinger derivative. -/
theorem _root_.DifferentiableAt.wirtingerDerivBar_eq_zero (hf : DifferentiableAt ℂ f z) :
    wirtingerDerivBar f z = 0 :=
  (differentiableAt_complex_iff_wirtingerDerivBar_eq_zero (hf.restrictScalars ℝ)).mp hf

/-- **Holomorphic characterization.** On an open set a real-differentiable function is
holomorphic iff its antiholomorphic Wirtinger derivative vanishes identically. -/
theorem differentiableOn_complex_iff_wirtingerDerivBar_eq_zero (hU : IsOpen U)
    (hf : DifferentiableOn ℝ f U) :
    DifferentiableOn ℂ f U ↔ ∀ z ∈ U, wirtingerDerivBar f z = 0 :=
  ⟨fun hd z hz ↦ ((hd z hz).differentiableAt (hU.mem_nhds hz)).wirtingerDerivBar_eq_zero,
    fun h z hz ↦ ((differentiableAt_complex_iff_wirtingerDerivBar_eq_zero
      ((hf z hz).differentiableAt (hU.mem_nhds hz))).mpr (h z hz)).differentiableWithinAt⟩

/-- Where `f` is holomorphic the holomorphic Wirtinger derivative is the ordinary complex
derivative. -/
theorem _root_.DifferentiableAt.wirtingerDeriv_eq_deriv (hf : DifferentiableAt ℂ f z) :
    wirtingerDeriv f z = deriv f z := by
  obtain ⟨hr, hCR⟩ := differentiableAt_complex_iff_differentiableAt_real.mp hf
  rw [complexOfReal_deriv hr hCR, wirtingerDeriv, hCR, smul_smul, I_mul_I]
  module

/-- Leibniz product rule for `wirtingerDeriv`, for a scalar function times a vector function. -/
@[to_fun wirtingerDeriv_fun_smul]
theorem wirtingerDeriv_smul {c : ℂ → ℂ} (hc : DifferentiableAt ℝ c z)
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDeriv (c • f) z = c z • wirtingerDeriv f z + wirtingerDeriv c z • f z := by
  simp only [wirtingerDeriv, fderiv_smul hc hf, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

/-- Leibniz product rule for `wirtingerDerivBar`, for a scalar function times a vector function. -/
@[to_fun wirtingerDerivBar_fun_smul]
theorem wirtingerDerivBar_smul {c : ℂ → ℂ} (hc : DifferentiableAt ℝ c z)
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDerivBar (c • f) z =
      c z • wirtingerDerivBar f z + wirtingerDerivBar c z • f z := by
  simp only [wirtingerDerivBar, fderiv_smul hc hf, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

/-- **Wirtinger chain rule** for the holomorphic derivative, for a vector function composed
with a scalar function:
`wirtingerDeriv (g ∘ f) z = wirtingerDeriv f z • wirtingerDeriv g (f z) +
conj (wirtingerDerivBar f z) • wirtingerDerivBar g (f z)`. -/
theorem wirtingerDeriv_scomp {f : ℂ → ℂ} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDeriv (g ∘ f) z =
      wirtingerDeriv f z • wirtingerDeriv g (f z) +
        conj (wirtingerDerivBar f z) • wirtingerDerivBar g (f z) := by
  simp only [wirtingerDeriv, fderiv_comp z hg hf, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_smul_wirtingerDeriv_add g _ (fderiv ℝ f z _)]
  set a := wirtingerDeriv g (f z)
  set b := wirtingerDerivBar g (f z)
  simp only [wirtingerDerivBar, smul_add, smul_sub, smul_smul, smul_eq_mul, map_mul, map_add,
    conj_I, map_div₀, map_one, map_ofNat]
  match_scalars <;> ring

/-- **Wirtinger chain rule** for the antiholomorphic derivative, for a vector function composed
with a scalar function:
`wirtingerDerivBar (g ∘ f) z = wirtingerDerivBar f z • wirtingerDeriv g (f z) +
conj (wirtingerDeriv f z) • wirtingerDerivBar g (f z)`. -/
theorem wirtingerDerivBar_scomp {f : ℂ → ℂ} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDerivBar (g ∘ f) z =
      wirtingerDerivBar f z • wirtingerDeriv g (f z) +
        conj (wirtingerDeriv f z) • wirtingerDerivBar g (f z) := by
  simp only [wirtingerDerivBar, fderiv_comp z hg hf, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_smul_wirtingerDeriv_add g _ (fderiv ℝ f z _)]
  set a := wirtingerDeriv g (f z)
  set b := wirtingerDerivBar g (f z)
  simp only [wirtingerDeriv, smul_add, smul_smul, smul_eq_mul, map_mul, map_sub,
    conj_I, map_div₀, map_one, map_ofNat]
  match_scalars <;> ring

end General

section ComplexValued

variable {f g : ℂ → ℂ} {z : ℂ}

/-- The holomorphic Wirtinger derivative of the identity is `1`. -/
@[to_fun (attr := simp) wirtingerDeriv_fun_id]
theorem wirtingerDeriv_id (z : ℂ) : wirtingerDeriv id z = 1 := by
  simp only [wirtingerDeriv, fderiv_id, ContinuousLinearMap.coe_id', id, smul_eq_mul]
  linear_combination (-1 / 2 : ℂ) * I_mul_I

/-- The antiholomorphic Wirtinger derivative of the identity vanishes. -/
@[to_fun (attr := simp) wirtingerDerivBar_fun_id]
theorem wirtingerDerivBar_id (z : ℂ) : wirtingerDerivBar id z = 0 := by
  simp only [wirtingerDerivBar, fderiv_id, ContinuousLinearMap.coe_id', id, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * I_mul_I

/-- Conjugation swaps the Wirtinger derivatives:
`wirtingerDeriv (conj ∘ f) z = conj (wirtingerDerivBar f z)`. -/
@[to_fun wirtingerDeriv_fun_conj_comp]
theorem wirtingerDeriv_conj_comp (f : ℂ → ℂ) (z : ℂ) :
    wirtingerDeriv (conj ∘ f) z = conj (wirtingerDerivBar f z) :=
  wirtingerDeriv_star f z

/-- Conjugation swaps the Wirtinger derivatives:
`wirtingerDerivBar (conj ∘ f) z = conj (wirtingerDeriv f z)`. -/
@[to_fun wirtingerDerivBar_fun_conj_comp]
theorem wirtingerDerivBar_conj_comp (f : ℂ → ℂ) (z : ℂ) :
    wirtingerDerivBar (conj ∘ f) z = conj (wirtingerDeriv f z) :=
  wirtingerDerivBar_star f z

/-- The holomorphic Wirtinger derivative of complex conjugation vanishes. -/
theorem wirtingerDeriv_conj (z : ℂ) : wirtingerDeriv conj z = 0 := by
  simpa only [id_eq, wirtingerDerivBar_id, map_zero] using wirtingerDeriv_fun_conj_comp id z

/-- The antiholomorphic Wirtinger derivative of complex conjugation is `1`. -/
theorem wirtingerDerivBar_conj (z : ℂ) : wirtingerDerivBar conj z = 1 := by
  simpa only [id_eq, wirtingerDeriv_id, map_one] using wirtingerDerivBar_fun_conj_comp id z

/-- Leibniz product rule for `wirtingerDeriv`, for two complex-valued functions. -/
@[to_fun wirtingerDeriv_fun_mul]
theorem wirtingerDeriv_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDeriv (f * g) z = f z * wirtingerDeriv g z + g z * wirtingerDeriv f z := by
  simpa only [smul_eq_mul, mul_comm (wirtingerDeriv f z)] using wirtingerDeriv_smul hf hg

/-- Leibniz product rule for `wirtingerDerivBar`, for two complex-valued functions. -/
@[to_fun wirtingerDerivBar_fun_mul]
theorem wirtingerDerivBar_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDerivBar (f * g) z = f z * wirtingerDerivBar g z + g z * wirtingerDerivBar f z := by
  simpa only [smul_eq_mul, mul_comm (wirtingerDerivBar f z)] using wirtingerDerivBar_smul hf hg

/-- **Wirtinger chain rule** for the holomorphic derivative, for two complex-valued functions:
`wirtingerDeriv (g ∘ f) z = wirtingerDeriv g (f z) * wirtingerDeriv f z +
wirtingerDerivBar g (f z) * conj (wirtingerDerivBar f z)`. -/
theorem wirtingerDeriv_comp (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    wirtingerDeriv (g ∘ f) z =
      wirtingerDeriv g (f z) * wirtingerDeriv f z +
        wirtingerDerivBar g (f z) * conj (wirtingerDerivBar f z) := by
  simpa only [smul_eq_mul, mul_comm (wirtingerDeriv g (f z)),
    mul_comm (wirtingerDerivBar g (f z))] using wirtingerDeriv_scomp hg hf

/-- **Wirtinger chain rule** for the antiholomorphic derivative, for two complex-valued functions:
`wirtingerDerivBar (g ∘ f) z = wirtingerDeriv g (f z) * wirtingerDerivBar f z +
wirtingerDerivBar g (f z) * conj (wirtingerDeriv f z)`. -/
theorem wirtingerDerivBar_comp (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    wirtingerDerivBar (g ∘ f) z =
      wirtingerDeriv g (f z) * wirtingerDerivBar f z +
        wirtingerDerivBar g (f z) * conj (wirtingerDeriv f z) := by
  simpa only [smul_eq_mul, mul_comm (wirtingerDeriv g (f z)),
    mul_comm (wirtingerDerivBar g (f z))] using wirtingerDerivBar_scomp hg hf

end ComplexValued

end Complex
