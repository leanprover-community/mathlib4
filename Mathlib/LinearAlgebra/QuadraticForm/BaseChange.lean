/-
Copyright (c) 2026 Skip Garibaldi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skip Garibaldi
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Base change of quadratic maps without inverting `2`

For a quadratic map `Q : M → N` over a commutative ring `R` and a commutative `R`-algebra `A`,
there is a unique quadratic map `Q_A : A ⊗[R] M → A ⊗[R] N` with
`Q_A (a ⊗ₜ m) = (a * a) ⊗ₜ Q m`. Uniqueness is the root-namespace lemma `baseChange_ext`; this
file supplies existence with no hypothesis on `2` and no finiteness hypothesis on `M`.

## Construction

We follow the argument in, for example, {cite "garibaldi-petersson-racine-2024"}[GPR], 11.6.
Present `M` as a quotient of the free module `F := M →₀ R` via
`π := Finsupp.linearCombination R id`. On the free module, `Q ∘ π` has a bilinear representative
`B` (`LinearMap.BilinMap.toQuadraticMap_surjective`); base change `B` and take the diagonal to get
a quadratic map on `A ⊗[R] F`. Every generator `a ⊗ₜ k` of the kernel of `π_A`, with `k ∈ ker π`,
lies in the radical of that map, so it descends to `(A ⊗[R] F) ⧸ ker π_A ≃ A ⊗[R] M`
(`QuadraticMap.lift`, right exactness of `⊗`).

## Main definitions

* `QuadraticMap.baseChange A Q : QuadraticMap A (A ⊗[R] M) (A ⊗[R] N)`.
* `QuadraticForm.baseChange A Q : QuadraticForm A (A ⊗[R] M)`.

## Main results

* `QuadraticMap.baseChange_tmul`, `QuadraticForm.baseChange_tmul`: the defining formula.
* `QuadraticMap.polar_baseChange_tmul`, `QuadraticForm.polar_baseChange_tmul`: the polar form on
  pure tensors.
* `QuadraticForm.polarBilin_baseChange`: the polar form of the base change is the base change of
  the polar form.
* `QuadraticForm.associated_baseChange`: the same for the associated bilinear form, when `2` is
  invertible.

## References

* {cite "garibaldi-petersson-racine-2024"}[S. Garibaldi, H. P. Petersson, M. L. Racine,
  _Albert Algebras over Commutative Rings_], 11.6.
-/

public noncomputable section

open TensorProduct
open LinearMap (BilinMap)

namespace QuadraticMap

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section Presentation

variable (R M) in
/-- The free presentation `R^(M) → M` used to build the base change. -/
private abbrev presentation : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id

private theorem presentation_surjective : Function.Surjective (presentation R M) :=
  Finsupp.linearCombination_id_surjective R M

/-- A bilinear representative of `Q` pulled back to the free module `M →₀ R`. -/
private def freeBilin (Q : QuadraticMap R M N) : BilinMap R (M →₀ R) N :=
  (BilinMap.toQuadraticMap_surjective (Q.comp (presentation R M))).choose

private theorem freeBilin_apply_self (Q : QuadraticMap R M N) (f : M →₀ R) :
    Q.freeBilin f f = Q (presentation R M f) := by
  rw [← BilinMap.toQuadraticMap_apply, freeBilin,
    (BilinMap.toQuadraticMap_surjective (Q.comp (presentation R M))).choose_spec, comp_apply]

private theorem freeBilin_add_flip (Q : QuadraticMap R M N) (f g : M →₀ R) :
    Q.freeBilin f g + Q.freeBilin g f = polar Q (presentation R M f) (presentation R M g) := by
  rw [← BilinMap.polar_toQuadraticMap, freeBilin,
    (BilinMap.toQuadraticMap_surjective (Q.comp (presentation R M))).choose_spec]
  simp [polar]

end Presentation

section FreeBaseChange

variable (A) in
/-- The base change of `Q ∘ π` to `A ⊗[R] (M →₀ R)`, before descending along `π_A`. -/
private def freeBaseChange (Q : QuadraticMap R M N) :
    QuadraticMap A (A ⊗[R] (M →₀ R)) (A ⊗[R] N) :=
  (Q.freeBilin.baseChange A).toQuadraticMap

private theorem freeBaseChange_tmul (Q : QuadraticMap R M N) (a : A) (f : M →₀ R) :
    Q.freeBaseChange A (a ⊗ₜ f) = (a * a) ⊗ₜ Q (presentation R M f) := by
  rw [freeBaseChange, BilinMap.toQuadraticMap_apply, BilinMap.baseChange_tmul,
    freeBilin_apply_self]

private theorem polar_freeBaseChange_tmul (Q : QuadraticMap R M N) (a b : A) (f g : M →₀ R) :
    polar (Q.freeBaseChange A) (a ⊗ₜ f) (b ⊗ₜ g) =
      (a * b) ⊗ₜ polar Q (presentation R M f) (presentation R M g) := by
  rw [freeBaseChange, BilinMap.polar_toQuadraticMap, BilinMap.baseChange_tmul,
    BilinMap.baseChange_tmul, mul_comm b a, ← tmul_add, freeBilin_add_flip]

/-- Every `a ⊗ₜ k` with `π k = 0` lies in the radical of `freeBaseChange`. -/
private theorem tmul_mem_radical_freeBaseChange (Q : QuadraticMap R M N) (a : A) {k : M →₀ R}
    (hk : presentation R M k = 0) : a ⊗ₜ k ∈ (Q.freeBaseChange A).radical := by
  refine ⟨by simp [freeBaseChange_tmul, hk], ?_⟩
  refine TensorProduct.AlgebraTensorModule.ext fun b g ↦ ?_
  simp [polar_freeBaseChange_tmul, hk]

/-- The kernel of `π_A` lies in the radical of `freeBaseChange`, by right exactness of `⊗`. -/
private theorem ker_baseChange_presentation_le_radical (Q : QuadraticMap R M N) :
    LinearMap.ker ((presentation R M).baseChange A) ≤ (Q.freeBaseChange A).radical := by
  intro x hx
  have hexact : Function.Exact ((LinearMap.ker (presentation R M)).subtype.lTensor A)
      ((presentation R M).lTensor A) :=
    lTensor_exact A (LinearMap.exact_subtype_ker_map _) presentation_surjective
  obtain ⟨y, rfl⟩ := (hexact x).mp (by simpa [← LinearMap.baseChange_eq_lTensor] using hx)
  clear hx
  induction y using TensorProduct.inductionOn with
  | tmul a k => exact tmul_mem_radical_freeBaseChange Q a k.prop
  | add y z hy hz => simpa using add_mem hy hz

end FreeBaseChange

section BaseChange

private theorem baseChange_presentation_surjective :
    Function.Surjective ((presentation R M).baseChange A) :=
  LinearMap.baseChange_surjective A presentation_surjective

variable (A) in
/-- **Base change of a quadratic map** along `R → A`, with no hypothesis on `2` and no
finiteness hypothesis on `M`. It is the unique quadratic map with
`Q_A (a ⊗ₜ m) = (a * a) ⊗ₜ Q m` (`baseChange_tmul`, `baseChange_ext`). -/
def baseChange (Q : QuadraticMap R M N) : QuadraticMap A (A ⊗[R] M) (A ⊗[R] N) :=
  ((Q.freeBaseChange A).lift _ (ker_baseChange_presentation_le_radical Q)).comp
    ((presentation R M).baseChange A |>.quotKerEquivOfSurjective
      baseChange_presentation_surjective).symm.toLinearMap

/-- Pulled back along `π_A`, the base change is the free base change. -/
private theorem baseChange_comp_presentation (Q : QuadraticMap R M N) :
    (Q.baseChange A).comp ((presentation R M).baseChange A) = Q.freeBaseChange A := by
  refine QuadraticMap.ext fun x ↦ ?_
  have : ((presentation R M).baseChange A |>.quotKerEquivOfSurjective
      baseChange_presentation_surjective).symm ((presentation R M).baseChange A x) =
      Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [comp_apply, baseChange, comp_apply, LinearEquiv.coe_toLinearMap, this, lift_mk]

@[simp]
theorem baseChange_tmul (Q : QuadraticMap R M N) (a : A) (m : M) :
    Q.baseChange A (a ⊗ₜ m) = (a * a) ⊗ₜ Q m := by
  obtain ⟨f, rfl⟩ := presentation_surjective (R := R) m
  rw [← LinearMap.baseChange_tmul, ← comp_apply, baseChange_comp_presentation,
    freeBaseChange_tmul]

/-- The polar form of the base change on pure tensors. -/
theorem polar_baseChange_tmul (Q : QuadraticMap R M N) (a b : A) (m n : M) :
    polar (Q.baseChange A) (a ⊗ₜ m) (b ⊗ₜ n) = (a * b) ⊗ₜ polar Q m n := by
  obtain ⟨f, rfl⟩ := presentation_surjective (R := R) m
  obtain ⟨g, rfl⟩ := presentation_surjective (R := R) n
  have h := congr($(baseChange_comp_presentation (A := A) Q) (a ⊗ₜ f + b ⊗ₜ g))
  rw [← polar_freeBaseChange_tmul, polar, polar, ← h, ← baseChange_comp_presentation (A := A) Q]
  simp only [comp_apply, map_add, LinearMap.baseChange_tmul]

end BaseChange

end QuadraticMap

namespace QuadraticForm

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

open LinearMap (BilinForm)

variable (A) in
/-- **Base change of a quadratic form** along `R → A`, with no hypothesis on `2`. It is the
unique quadratic form with `Q_A (a ⊗ₜ m) = Q m • (a * a)` (`baseChange_tmul`,
`baseChange_ext`). -/
protected def baseChange (Q : QuadraticForm R M) : QuadraticForm A (A ⊗[R] M) :=
  (AlgebraTensorModule.rid R A A).toLinearMap.compQuadraticMap (QuadraticMap.baseChange A Q)

@[simp]
theorem baseChange_tmul (Q : QuadraticForm R M) (a : A) (m : M) :
    Q.baseChange A (a ⊗ₜ m) = Q m • (a * a) := by
  simp [QuadraticForm.baseChange]

theorem polar_baseChange_tmul (Q : QuadraticForm R M) (a b : A) (m n : M) :
    QuadraticMap.polar (Q.baseChange A) (a ⊗ₜ m) (b ⊗ₜ n) = QuadraticMap.polar Q m n • (a * b) := by
  have h := congrArg (AlgebraTensorModule.rid R A A)
    (QuadraticMap.polar_baseChange_tmul (A := A) Q a b m n)
  simpa [QuadraticForm.baseChange, QuadraticMap.polar] using h

/-- The polar form of the base change is the base change of the polar form. -/
theorem polarBilin_baseChange (Q : QuadraticForm R M) :
    QuadraticMap.polarBilin (Q.baseChange A) =
      BilinForm.baseChange A (QuadraticMap.polarBilin Q) := by
  ext m n
  simp [polar_baseChange_tmul]

theorem associated_baseChange [Invertible (2 : R)] [Invertible (2 : A)] (Q : QuadraticForm R M) :
    QuadraticMap.associated (R := A) (Q.baseChange A) =
      BilinForm.baseChange A (QuadraticMap.associated (R := R) Q) := by
  ext m n
  simp only [AlgebraTensorModule.curry_apply, curry_apply, LinearMap.coe_restrictScalars,
    QuadraticMap.associated_apply, ← tmul_add, baseChange_tmul, BilinForm.baseChange_tmul, mul_one]
  rw [← sub_smul, ← sub_smul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
  simp only [Module.End.smul_def, QuadraticMap.half_moduleEnd_apply_eq_half_smul, smul_eq_mul,
    map_mul]
  congr 1
  refine invOf_eq_right_inv ?_
  rw [← map_ofNat (algebraMap R A) 2, ← map_mul, mul_invOf_self, map_one]

end QuadraticForm
