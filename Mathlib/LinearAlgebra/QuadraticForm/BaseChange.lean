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
# Tensor products of quadratic and symmetric bilinear maps, and base change

Let `R → A` be a map of commutative rings, `Q : M → N` a quadratic map over `R`, and
`b : V × V → W` a symmetric bilinear map over `A`. There is a unique quadratic map
`b ⊗ Q : V ⊗[R] M → W ⊗[R] N` over `A` with `(b ⊗ Q) (v ⊗ₜ m) = b v v ⊗ₜ Q m` whose polar form is
`b ⊗ polar Q`. This holds with no hypothesis on `2` and no finiteness hypothesis on `M`.
Taking `b` to be multiplication on `A` gives the base change `Q_A : A ⊗[R] M → A ⊗[R] N`, the
unique quadratic map with `Q_A (a ⊗ₜ m) = (a * a) ⊗ₜ Q m`; uniqueness is the root-namespace lemma
`baseChange_ext`.

Unlike `QuadraticMap.tensorDistrib`, which tensors two quadratic maps and needs `2` to be
invertible, one factor here is bilinear.

## Construction

We follow the argument in, for example, {cite "garibaldi-petersson-racine-2024"}[GPR],
Proposition 11.4 and Corollary 11.5. Present `M` as a quotient of the free module `F := M →₀ R`
via `π := Finsupp.linearCombination R id`. On the free module, `Q ∘ π` has a bilinear
representative `B` (`LinearMap.BilinMap.toQuadraticMap_surjective`); take the diagonal of `b ⊗ B`
to get a quadratic map on `V ⊗[R] F`. Every generator `v ⊗ₜ k` of the kernel of
`id ⊗ π : V ⊗[R] F → V ⊗[R] M`, with `k ∈ ker π`, lies in the radical of that map because `b` is
symmetric, so it descends to `(V ⊗[R] F) ⧸ ker (id ⊗ π) ≃ V ⊗[R] M` (`QuadraticMap.lift`, right
exactness of `⊗`).

## Main definitions

* `QuadraticMap.bilinTmul b hb Q : QuadraticMap A (V ⊗[R] M) (W ⊗[R] N)`, where
  `hb : ∀ x y, b x y = b y x`.
* `QuadraticMap.baseChange A Q : QuadraticMap A (A ⊗[R] M) (A ⊗[R] N)`.
* `QuadraticForm.baseChange A Q : QuadraticForm A (A ⊗[R] M)`.

## Main results

* `QuadraticMap.bilinTmul_tmul`, `QuadraticMap.baseChange_tmul`, `QuadraticForm.baseChange_tmul`:
  the defining formula.
* `QuadraticMap.polar_bilinTmul_tmul`, `QuadraticMap.polarBilin_bilinTmul`: the polar form of
  `b ⊗ Q` is `b ⊗ polar Q`.
* `QuadraticMap.polar_baseChange_tmul`, `QuadraticForm.polar_baseChange_tmul`: the polar form of
  the base change on pure tensors.
* `QuadraticMap.polarBilin_baseChange`, `QuadraticForm.polarBilin_baseChange`: the polar form of
  the base change is the base change of the polar form.
* `QuadraticForm.associated_baseChange`: the same for the associated bilinear form, when `2` is
  invertible.
* `QuadraticForm.baseChange_eq_tmul`: when `2` is invertible, the base change is
  `QuadraticForm.tmul QuadraticMap.sq Q`, its definition before this file.

## References

* {cite "garibaldi-petersson-racine-2024"}[S. Garibaldi, H. P. Petersson, M. L. Racine,
  _Albert Algebras over Commutative Rings_], Proposition 11.4 and Corollary 11.5.
-/

public noncomputable section

open TensorProduct
open LinearMap (BilinMap)

namespace QuadraticMap

variable {R A M N V W : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
  [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

section Presentation

variable (R M) in
/-- The free presentation `R^(M) → M` used in the construction. -/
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

variable (A M V) in
/-- The presentation tensored with `V`, as an `A`-linear map. -/
private abbrev presentationTensor : V ⊗[R] (M →₀ R) →ₗ[A] V ⊗[R] M :=
  AlgebraTensorModule.lTensor A V (presentation R M)

private theorem presentationTensor_surjective :
    Function.Surjective (presentationTensor (R := R) A M V) :=
  LinearMap.lTensor_surjective V presentation_surjective

end Presentation

section Free

/-- The quadratic map `b ⊗ (Q ∘ π)` on `V ⊗[R] (M →₀ R)`, before descending along `id ⊗ π`. -/
private def freeBilinTmul (b : BilinMap A V W) (Q : QuadraticMap R M N) :
    QuadraticMap A (V ⊗[R] (M →₀ R)) (W ⊗[R] N) :=
  (b.tmul Q.freeBilin).toQuadraticMap

private theorem freeBilinTmul_tmul (b : BilinMap A V W) (Q : QuadraticMap R M N) (v : V)
    (f : M →₀ R) : freeBilinTmul b Q (v ⊗ₜ f) = b v v ⊗ₜ Q (presentation R M f) := by
  rw [freeBilinTmul, BilinMap.toQuadraticMap_apply, BilinMap.tensorDistrib_tmul,
    freeBilin_apply_self]

private theorem polar_freeBilinTmul_tmul {b : BilinMap A V W} (hb : ∀ x y, b x y = b y x)
    (Q : QuadraticMap R M N) (v w : V) (f g : M →₀ R) :
    polar (freeBilinTmul b Q) (v ⊗ₜ f) (w ⊗ₜ g) =
      b v w ⊗ₜ polar Q (presentation R M f) (presentation R M g) := by
  rw [freeBilinTmul, BilinMap.polar_toQuadraticMap, BilinMap.tensorDistrib_tmul,
    BilinMap.tensorDistrib_tmul, hb w v, ← tmul_add, freeBilin_add_flip]

/-- Every `v ⊗ₜ k` with `π k = 0` lies in the radical of `freeBilinTmul`. -/
private theorem tmul_mem_radical_freeBilinTmul {b : BilinMap A V W} (hb : ∀ x y, b x y = b y x)
    (Q : QuadraticMap R M N) (v : V) {k : M →₀ R} (hk : presentation R M k = 0) :
    v ⊗ₜ k ∈ (freeBilinTmul b Q).radical := by
  refine ⟨by simp [freeBilinTmul_tmul, hk], ?_⟩
  refine TensorProduct.AlgebraTensorModule.ext fun w g ↦ ?_
  simp [polar_freeBilinTmul_tmul hb, hk]

/-- The kernel of `id ⊗ π` lies in the radical of `freeBilinTmul`, by right exactness of `⊗`. -/
private theorem ker_presentationTensor_le_radical {b : BilinMap A V W}
    (hb : ∀ x y, b x y = b y x) (Q : QuadraticMap R M N) :
    LinearMap.ker (presentationTensor A M V) ≤ (freeBilinTmul b Q).radical := by
  intro x hx
  have hexact : Function.Exact ((LinearMap.ker (presentation R M)).subtype.lTensor V)
      ((presentation R M).lTensor V) :=
    lTensor_exact V (LinearMap.exact_subtype_ker_map _) presentation_surjective
  obtain ⟨y, rfl⟩ := (hexact x).mp hx
  clear hx
  induction y using TensorProduct.inductionOn with
  | tmul v k => exact tmul_mem_radical_freeBilinTmul hb Q v k.prop
  | add y z hy hz => simpa using add_mem hy hz

end Free

section BilinTmul

/-- **The tensor product of a symmetric bilinear map and a quadratic map**, with no hypothesis
on `2` and no finiteness hypothesis on `M`. It is a quadratic map over `A` with
`(b ⊗ Q) (v ⊗ₜ m) = b v v ⊗ₜ Q m` (`bilinTmul_tmul`) and polar form `b ⊗ polar Q`
(`polarBilin_bilinTmul`). -/
def bilinTmul (b : BilinMap A V W) (hb : ∀ x y, b x y = b y x) (Q : QuadraticMap R M N) :
    QuadraticMap A (V ⊗[R] M) (W ⊗[R] N) :=
  ((freeBilinTmul b Q).lift _ (ker_presentationTensor_le_radical hb Q)).comp
    ((presentationTensor A M V).quotKerEquivOfSurjective
      presentationTensor_surjective).symm.toLinearMap

variable {b : BilinMap A V W} (hb : ∀ x y, b x y = b y x)

/-- Pulled back along `id ⊗ π`, `b ⊗ Q` is the quadratic map built on the free module. -/
private theorem bilinTmul_comp_presentationTensor (Q : QuadraticMap R M N) :
    (bilinTmul b hb Q).comp (presentationTensor A M V) = freeBilinTmul b Q := by
  refine QuadraticMap.ext fun x ↦ ?_
  simp only [comp_apply, bilinTmul, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply, lift_mk]

@[simp]
theorem bilinTmul_tmul (Q : QuadraticMap R M N) (v : V) (m : M) :
    bilinTmul b hb Q (v ⊗ₜ m) = b v v ⊗ₜ Q m := by
  obtain ⟨f, rfl⟩ := presentation_surjective (R := R) m
  rw [← AlgebraTensorModule.lTensor_tmul (A := A), ← comp_apply,
    bilinTmul_comp_presentationTensor, freeBilinTmul_tmul]

/-- The polar form of `b ⊗ Q` on pure tensors. -/
theorem polar_bilinTmul_tmul (Q : QuadraticMap R M N) (v w : V) (m n : M) :
    polar (bilinTmul b hb Q) (v ⊗ₜ m) (w ⊗ₜ n) = b v w ⊗ₜ polar Q m n := by
  obtain ⟨f, rfl⟩ := presentation_surjective (R := R) m
  obtain ⟨g, rfl⟩ := presentation_surjective (R := R) n
  have h := congr($(bilinTmul_comp_presentationTensor hb Q) (v ⊗ₜ f + w ⊗ₜ g))
  rw [← polar_freeBilinTmul_tmul hb, polar, polar, ← h,
    ← bilinTmul_comp_presentationTensor hb Q]
  simp only [comp_apply, map_add, AlgebraTensorModule.lTensor_tmul]

/-- The polar form of `b ⊗ Q` is `b ⊗ polar Q`. -/
theorem polarBilin_bilinTmul (Q : QuadraticMap R M N) :
    polarBilin (bilinTmul b hb Q) = b.tmul (polarBilin Q) := by
  refine TensorProduct.AlgebraTensorModule.ext fun v m ↦ ?_
  refine TensorProduct.AlgebraTensorModule.ext fun w n ↦ ?_
  simp [polar_bilinTmul_tmul hb]

end BilinTmul

section BaseChange

variable (A) in
private theorem mul_comm' (x y : A) : LinearMap.mul A A x y = LinearMap.mul A A y x :=
  mul_comm x y

variable (A) in
/-- **Base change of a quadratic map** along `R → A`, with no hypothesis on `2` and no
finiteness hypothesis on `M`. It is the unique quadratic map with
`Q_A (a ⊗ₜ m) = (a * a) ⊗ₜ Q m` (`baseChange_tmul`, `baseChange_ext`). -/
def baseChange (Q : QuadraticMap R M N) : QuadraticMap A (A ⊗[R] M) (A ⊗[R] N) :=
  bilinTmul (LinearMap.mul A A) (mul_comm' A) Q

@[simp]
theorem baseChange_tmul (Q : QuadraticMap R M N) (a : A) (m : M) :
    Q.baseChange A (a ⊗ₜ m) = (a * a) ⊗ₜ Q m := by
  rw [baseChange, bilinTmul_tmul, LinearMap.mul_apply']

/-- The polar form of the base change on pure tensors. -/
theorem polar_baseChange_tmul (Q : QuadraticMap R M N) (a b : A) (m n : M) :
    polar (Q.baseChange A) (a ⊗ₜ m) (b ⊗ₜ n) = (a * b) ⊗ₜ polar Q m n := by
  rw [baseChange, polar_bilinTmul_tmul, LinearMap.mul_apply']

/-- The polar form of the base change is the base change of the polar form. -/
theorem polarBilin_baseChange (Q : QuadraticMap R M N) :
    polarBilin (Q.baseChange A) = (polarBilin Q).baseChange A :=
  polarBilin_bilinTmul (mul_comm' A) Q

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

/-- When `2` is invertible, the base change agrees with the tensor product `sq ⊗ Q`, which was
its definition before `QuadraticForm.baseChange` was generalized to drop that hypothesis. -/
theorem baseChange_eq_tmul [Invertible (2 : R)] (Q : QuadraticForm R M) :
    Q.baseChange A = QuadraticForm.tmul (QuadraticMap.sq (R := A)) Q :=
  baseChange_ext fun m ↦ by simp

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
