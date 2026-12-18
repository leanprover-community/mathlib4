/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.HodgeTheory.Complex.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Real.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Constructions

/-!
# Tate objects

The Tate object `K(m)` is the one-dimensional mixed Hodge structure of weight `-2m` and Hodge
type `(-m, -m)`.  Its underlying `K`-vector space is `Tate K m := K`, with complex model
`TateC m := ℂ` via `algebraMap K ℂ`.

## Main definitions

* `Tate K m`, `TateC m` : the type synonyms.
* `ComplexModel K (Tate K m) (TateC m)` and, for real `K`, `Complexification K (Tate K m) (TateC m)`
  with conjugation `star`.
* `W_k = ⊤` iff `-2m ≤ k`, and `F^p = ⊤` iff `p ≤ -m` (both `⊥` otherwise).
* `IsComplexMixedHodge K (Tate K m) (TateC m) HodgeFiltration.F` and
  `IsMixedHodge K (Tate K m) (TateC m)`.
-/

@[expose] public section

/-- The Tate object of weight `-2m`: a type synonym for `K`. -/
def Tate (K : Type*) (_m : ℤ) : Type _ := K

/-- The complex model of the Tate object of weight `-2m`: a type synonym for `ℂ`. -/
def TateC (_m : ℤ) : Type := ℂ

namespace Tate

variable (K : Type*) [Field K] (m : ℤ)

instance : AddCommGroup (Tate K m) := inferInstanceAs (AddCommGroup K)

instance : Module K (Tate K m) := inferInstanceAs (Module K K)

instance : AddCommGroup (TateC m) := inferInstanceAs (AddCommGroup ℂ)

instance : Module ℂ (TateC m) := inferInstanceAs (Module ℂ ℂ)

instance [Algebra K ℂ] : Module K (TateC m) := inferInstanceAs (Module K ℂ)

instance [Algebra K ℂ] : IsScalarTower K ℂ (TateC m) := inferInstanceAs (IsScalarTower K ℂ ℂ)

/-- The map `K → ℂ` exhibiting `TateC m` as the complex model of `Tate K m`. -/
def toExt [Algebra K ℂ] : Tate K m →ₗ[K] TateC m := Algebra.linearMap K ℂ

instance [Algebra K ℂ] : ComplexModel K (Tate K m) (TateC m) where
  toExt := toExt K m
  isBaseChange := IsBaseChange.linearMap K ℂ
  extend := ⟨fun U ↦ Submodule.span ℂ (toExt K m '' U),
    fun _ _ h ↦ Submodule.span_mono (Set.image_mono h)⟩
  extend_eq _ := rfl

/-- Complex conjugation on `TateC m`. -/
def conj : TateC m ≃ₗ⋆[ℂ] TateC m := starLinearEquiv ℂ (A := ℂ)

instance [Algebra K ℝ] [IsScalarTower K ℝ ℂ] : Complexification K (Tate K m) (TateC m) where
  conjEquiv := conj m
  conj_conj := star_star (R := ℂ)
  conj_toExt v := by
    change star (algebraMap K ℂ v) = algebraMap K ℂ v
    simp [IsScalarTower.algebraMap_apply K ℝ ℂ v, Complex.conj_ofReal]

instance : WeightFiltration K (Tate K m) where
  toHom := ⟨fun k ↦ if -2 * m ≤ k then ⊤ else ⊥, fun a b h ↦ by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | (exfalso; omega)⟩
  exists_eq_bot := ⟨-2 * m - 1, ite_eq_right (by omega)⟩
  exists_eq_top := ⟨-2 * m, ite_eq_left le_rfl⟩

instance : HodgeFiltration (TateC m) where
  toHom := ⟨fun p ↦ if OrderDual.ofDual p ≤ -m then ⊤ else ⊥, fun a b h ↦ by
    have := OrderDual.ofDual_le_ofDual.2 h
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | (exfalso; omega)⟩
  exists_eq_top := ⟨-m, ite_eq_left le_rfl⟩
  exists_eq_bot := ⟨-m + 1, ite_eq_right (by rw [OrderDual.ofDual_toDual]; omega)⟩

theorem W_eq : WeightFiltration.W (K := K) (V := Tate K m) =
    fun k ↦ if -2 * m ≤ k then ⊤ else ⊥ := rfl

theorem F_eq : HodgeFiltration.F (VC := TateC m) = fun p ↦ if p ≤ -m then ⊤ else ⊥ := rfl

variable [Algebra K ℂ]

theorem extend_bot : ComplexModel.extend (K := K) (V := Tate K m) (VC := TateC m) ⊥ = ⊥ := by
  rw [ComplexModel.extend_eq, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  rw [(Submodule.mem_bot K).1 hx, map_zero]

theorem extend_top : ComplexModel.extend (K := K) (V := Tate K m) (VC := TateC m) ⊤ = ⊤ := by
  rw [ComplexModel.extend_eq]
  have h1 : (1 : ℂ) ∈ Submodule.span ℂ (ScalarExtension.toExt (A := K) (B := ℂ) (M := Tate K m)
      (M' := TateC m) '' (⊤ : Submodule K (Tate K m))) :=
    Submodule.subset_span ⟨(1 : K), trivial, map_one (algebraMap K ℂ)⟩
  exact (Ideal.eq_top_iff_one (α := ℂ) _).2 h1

theorem weightC_eq : ComplexModel.weightC (K := K) (V := Tate K m) (VC := TateC m) =
    fun k ↦ if -2 * m ≤ k then ⊤ else ⊥ := by
  funext k
  change ComplexModel.extend (K := K) (V := Tate K m) (VC := TateC m)
    (if -2 * m ≤ k then ⊤ else ⊥) = _
  split_ifs
  · exact extend_top K m
  · exact extend_bot K m

instance : IsComplexMixedHodge K (Tate K m) (TateC m) HodgeFiltration.F where
  triple := by rw [weightC_eq]; exact IsMixedHodgeTriple.tate m

end Tate

namespace Tate

variable (K : Type*) [Field K] [Algebra K ℝ] [IsScalarTower K ℝ ℂ] (m : ℤ)

theorem conjF_eq : Complexification.conjF (K := K) (V := Tate K m) (VC := TateC m) =
    HodgeFiltration.F := by
  funext p
  change (if p ≤ -m then ⊤ else ⊥ : Submodule ℂ (TateC m)).map _ = _
  split_ifs with hp
  · rw [Submodule.map_top, LinearEquiv.range]
    exact (ite_eq_left hp).symm
  · rw [Submodule.map_bot]
    exact (ite_eq_right hp).symm

instance : IsMixedHodge K (Tate K m) (TateC m) where
  triple := by rw [conjF_eq, weightC_eq]; exact IsMixedHodgeTriple.tate m

end Tate

end
