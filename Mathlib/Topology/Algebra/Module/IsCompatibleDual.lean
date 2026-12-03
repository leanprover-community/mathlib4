/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-! # Compatible duals

Given a bilinear form `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`, we say that these (that is, `B`, `E` and `F`) form a
*compatible dual system* (`LinearMap.IsCompatibleDual`) if `B.flip` maps `F` onto the strong dual
of `E` (`StrongDual 𝕜 E`). In other words, for every `y : F`, `B.flip y : E →ₗ[𝕜] 𝕜` is continuous,
and moreover every element of `StrongDual 𝕜 E` can be realized as `B.flip y` for some choice of `y`.

Compatible dual systems are prevalent throughout functional analysis, and are the primary subject of
the Mackey–Arens theorem: given a dual system `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`, a locally convex topology
on `E` makes this a compatible dual system if and only if that topology lies between the weak
topology on `E` induced by `B` and the Mackey topology on `E` relative to `B`.

## Implementation notes

We choose to implement `IsCompatibleDual` as a `Prop`-valued class instead of carrying the data of
the inverse (i.e., the map `StrongDual 𝕜 E →ₗ[𝕜] F`). This avoids entirely any potential instance
diamonds (e.g., `B.IsCompatibleDual` and `B.flip.flip.IsCompatibleDual`).

In the literature, `B.flip` is often assumed to be injective (or rather, that `B` is separating).
However, we opt not to include this as part of the definition for several reasons.
First and foremost, most of the results involving `IsCompatibleDual` don't actually require
this assumption, and moreover, when we need it, we can nevertheless assume it separately.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- A topology on `E` is compatible with the bilinear form `B` if every
continuous linear functional on `E` has the form `B.flip f` for some `f : F`. -/
class IsCompatibleDual (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : Prop where
  range_flip : range B.flip = range (topDualPairing 𝕜 E)

namespace IsCompatibleDual

/-- A linear equivalence between `F` and the strong dual of `E` which is implemented by `B`
constitutes a compatible dual system. The converse also holds when `B.flip` is injective, see
`LinearMap.IsCompatibleDual.equiv` and `isCompatibleDual_and_injective_flip_iff`. -/
lemma of_linearEquiv (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (e : F ≃ₗ[𝕜] StrongDual 𝕜 E)
    (he : ∀ x y, e y x = B x y) : B.IsCompatibleDual where
  range_flip := by
    ext g
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e y, LinearMap.ext fun x ↦ he x y⟩
    · rintro ⟨f, rfl⟩
      refine ⟨e.symm f, LinearMap.ext fun x ↦ ?_⟩
      simp [← he]

variable (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [hB : B.IsCompatibleDual]

lemma continuous_eval (y : F) : Continuous (B · y) := by
  obtain ⟨f, hf⟩ : B.flip y ∈ range (topDualPairing 𝕜 E) := hB.range_flip ▸ mem_range_self _ y
  convert f.continuous using 1
  ext x
  simpa using congr($hf.symm x)

/-- The map `F →ₗ[𝕜] StrongDual 𝕜 E` induced by `B.IsCompatibleDual`. -/
@[expose] def toStrongDual : F →ₗ[𝕜] StrongDual 𝕜 E where
  toFun y := ⟨B.flip y, continuous_eval B y⟩
  map_add' _ _ := ContinuousLinearMap.ext fun x ↦ map_add (B x) _ _
  map_smul' _ _ := ContinuousLinearMap.ext fun x ↦ map_smul (B x) _ _

@[simp]
lemma toStrongDual_apply_apply (y : F) (x : E) : toStrongDual B y x = B x y := rfl

lemma toStrongDual_surjective : Function.Surjective (toStrongDual B) := fun f ↦
  have ⟨y, hy⟩ := hB.range_flip ▸ mem_range_self (topDualPairing 𝕜 E) f
  ⟨y, ContinuousLinearMap.ext fun x ↦ congr($hy x)⟩

lemma toStrongDual_injective_iff :
    Function.Injective (toStrongDual B) ↔ Function.Injective B.flip := by
  simp [Function.Injective, ContinuousLinearMap.ext_iff, LinearMap.ext_iff]

/-- Linear equivalence of `F` with `StrongDual 𝕜 E` obtained from `B.IsCompatibleDual` and
the injectivity of `B.flip`. This has a non-computable inverse via `LinearEquiv.ofBijective`. In
type-specific cases, it is preferred to use an existing equivalence. -/
noncomputable def equiv (h : Function.Injective B.flip) : F ≃ₗ[𝕜] StrongDual 𝕜 E :=
  .ofBijective (toStrongDual B) ⟨(toStrongDual_injective_iff B).mpr h, toStrongDual_surjective B⟩

variable {B}

@[simp]
lemma equiv_apply_apply (h : Function.Injective B.flip) (y : F) (x : E) :
    equiv B h y x = B x y := by
  rfl

@[simp]
lemma apply_equiv_symm_apply (h : Function.Injective B.flip) (f : StrongDual 𝕜 E) (x : E) :
    B x ((equiv B h).symm f) = f x := by
  rw [← equiv_apply_apply h, LinearEquiv.apply_symm_apply]

lemma equiv_eq (h : Function.Injective B.flip) (e : F ≃ₗ[𝕜] StrongDual 𝕜 E)
    (he : ∀ x y, e y x = B x y) : equiv B h = e :=
  LinearEquiv.ext fun y ↦ ContinuousLinearMap.ext fun x ↦ (he x y).symm

instance : B.flip.flip.IsCompatibleDual := hB

end IsCompatibleDual

lemma isCompatibleDual_and_injective_flip_iff (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.IsCompatibleDual ∧ Function.Injective B.flip ↔
      ∃ e : F ≃ₗ[𝕜] StrongDual 𝕜 E, ∀ x y, e y x = B x y := by
  refine ⟨fun ⟨_, h⟩ ↦ ⟨IsCompatibleDual.equiv B h, fun _ _ ↦ rfl⟩, fun ⟨e, he⟩ ↦ ?_⟩
  refine ⟨.of_linearEquiv B e he, fun y₁ y₂ h ↦ e.injective ?_⟩
  ext x
  simpa [he] using congr($h x)

instance : (topDualPairing 𝕜 E).flip.IsCompatibleDual :=
  .of_linearEquiv _ (.refl 𝕜 _) fun _ _ ↦ rfl

lemma topDualPairing_injective : Function.Injective (topDualPairing 𝕜 E) :=
  fun _ _ h ↦ ContinuousLinearMap.ext fun x ↦ congr($h x)

@[simp]
lemma IsCompatibleDual.equiv_flip_topDualPairing :
    equiv (topDualPairing 𝕜 E).flip topDualPairing_injective = .refl 𝕜 _ :=
  equiv_eq _ _ fun _ _ ↦ rfl

end LinearMap
