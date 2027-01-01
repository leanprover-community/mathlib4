/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.Coalgebra.PointwiseNilpotent

/-!
# Graded coalgebras

A family of submodules `𝒞 : ι → Submodule R C` of a coalgebra grades the comultiplication if
`comul` carries each `𝒞 n` into `TensorProduct.grade 𝒞 𝒞 n`. For such a family indexed by `ℕ`
and spanning `C`, a linear map from `C` to an algebra that agrees with the convolution unit on
`𝒞 0` is invertible for the convolution product.

The family is not required to be a direct sum decomposition, so the results also apply to
exhaustive coalgebra filtrations.

## Main declarations

* `SetLike.GradedComul 𝒞`: the comultiplication carries `𝒞 n` into `TensorProduct.grade 𝒞 𝒞 n`.
* `LinearMap.isPointwiseConvNilpotent_of_forall_mem_zero`: a map vanishing on `𝒞 0` is pointwise
  nilpotent for the convolution product.
* `LinearMap.isUnit_of_forall_mem_zero`: a map agreeing with the convolution unit on `𝒞 0` is a
  unit of the convolution algebra.
-/

public section

open scoped TensorProduct

open Coalgebra WithConv

/-- The comultiplication carries `𝒞 n` into the degree-`n` part of `C ⊗[R] C`. -/
class SetLike.GradedComul {ι R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [CoalgebraStruct R C] [Add ι] (𝒞 : ι → Submodule R C) : Prop where
  comul_mem : ∀ ⦃n : ι⦄ {x : C}, x ∈ 𝒞 n → Coalgebra.comul x ∈ TensorProduct.grade 𝒞 𝒞 n

namespace LinearMap

variable {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Ring A] [Algebra R A] (𝒞 : ℕ → Submodule R C) [SetLike.GradedComul 𝒞]
  {f g : WithConv (C →ₗ[R] A)}

/-- If `f` vanishes in degree zero, then `f ^ k` vanishes in degrees below `k`. -/
theorem convPow_apply_eq_zero_of_lt (hf : ∀ a ∈ 𝒞 0, f a = 0) {m k : ℕ} (hmk : m < k) {x : C}
    (hx : x ∈ 𝒞 m) : (f ^ k) x = 0 := by
  induction k generalizing m x with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', convMul_apply]
    refine (TensorProduct.grade_le (S := ker (mul' R A ∘ₗ TensorProduct.map f.ofConv
      (f ^ k).ofConv))).2 (fun p q hpq a ha b hb ↦ ?_) (SetLike.GradedComul.comul_mem hx)
    rw [mem_ker, comp_apply, TensorProduct.map_tmul, mul'_apply]
    obtain rfl | hp := Nat.eq_zero_or_pos p
    · rw [hf a ha, zero_mul]
    · rw [ih (show q < k by omega) hb, mul_zero]

variable (htop : ⨆ n, 𝒞 n = ⊤)
include htop

/-- A map vanishing in degree zero is pointwise nilpotent for the convolution product. -/
theorem isPointwiseConvNilpotent_of_forall_mem_zero (hf : ∀ a ∈ 𝒞 0, f a = 0) :
    IsPointwiseConvNilpotent f := fun x ↦
  Submodule.iSup_induction 𝒞 (motive := fun x ↦ ∃ N, ∀ k, N ≤ k → (f ^ k) x = 0)
    (htop ▸ Submodule.mem_top)
    (fun n x hx ↦ ⟨n + 1, fun _ hk ↦ convPow_apply_eq_zero_of_lt 𝒞 hf hk hx⟩)
    ⟨0, fun _ _ ↦ map_zero _⟩
    fun a b ⟨Na, ha⟩ ⟨Nb, hb⟩ ↦ ⟨max Na Nb, fun k hk ↦ by
      rw [map_add, ha k (by omega), hb k (by omega), add_zero]⟩

/-- **Takeuchi's lemma**: a map that agrees with the convolution unit in degree zero is
invertible for the convolution product. -/
theorem isUnit_of_forall_mem_zero (hg : ∀ a ∈ 𝒞 0, g a = (1 : WithConv (C →ₗ[R] A)) a) :
    IsUnit g :=
  sub_sub_cancel 1 g ▸ (isPointwiseConvNilpotent_of_forall_mem_zero 𝒞 htop (f := 1 - g)
    fun a ha ↦ by simp [hg a ha]).isUnit_one_sub

end LinearMap
