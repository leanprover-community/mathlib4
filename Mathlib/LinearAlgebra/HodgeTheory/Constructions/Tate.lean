/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.HodgeTheory.Real.Defs
public import Mathlib.LinearAlgebra.HodgeTheory.Triple.Constructions

/-!
# Tate objects

The Tate object `K(m)` is the one-dimensional mixed Hodge structure of weight `-2m` and Hodge
type `(-m, -m)`. Its underlying `K`-vector space is `MixedHodge.Tate K m := K`, with complex
model `MixedHodge.TateC m := ℂ` via `algebraMap K ℂ`. For `K → ℝ`, its conjugation is `star`
(`MixedHodge.Tate.conj_eq`).

## Main definitions

* `MixedHodge.Tate K m`, `MixedHodge.TateC m` : the type synonyms.
* `W_k = ⊤` iff `-2m ≤ k`, and `F^p = ⊤` iff `p ≤ -m` (both `⊥` otherwise).
* `IsComplexMixedHodge K (Tate K m) (TateC m) (HodgeFiltration.F _)` and
  `IsMixedHodge K (Tate K m) (TateC m)`.

## Implementation notes

`Tate K m` and `TateC m` are definitionally `K` and `ℂ`; the structure map `Tate.toExt` and
`Tate.conj` are `algebraMap K ℂ` and `star` through these identifications. The proofs of
`conj_eq` and `span_ι_top` below compute with `K` and `ℂ` directly.

## References

* [P. Deligne, *Théorie de Hodge II*][deligne_hodge2]
* [C. Peters, J. Steenbrink, *Mixed Hodge Structures*, Chapter 3][peters_steenbrink2008]
-/

public section

open Module.BaseChange (ι)

namespace MixedHodge

/-- The Tate object of weight `-2m`: a type synonym for `K`. -/
@[expose] def Tate (K : Type*) (_m : ℤ) : Type _ := K

/-- The complexification of the Tate object of weight `-2m`: a type synonym for `ℂ`. -/
@[expose] def TateC (_m : ℤ) : Type := ℂ

namespace Tate

variable (K : Type*) [Field K] (m : ℤ)

instance : AddCommGroup (Tate K m) := inferInstanceAs (AddCommGroup K)

instance : Module K (Tate K m) := inferInstanceAs (Module K K)

instance : AddCommGroup (TateC m) := inferInstanceAs (AddCommGroup ℂ)

instance : Module ℂ (TateC m) := inferInstanceAs (Module ℂ ℂ)

instance [Algebra K ℂ] : Module K (TateC m) := inferInstanceAs (Module K ℂ)

instance [Algebra K ℂ] : IsScalarTower K ℂ (TateC m) := inferInstanceAs (IsScalarTower K ℂ ℂ)

/-- The map `K → ℂ` exhibiting `TateC m` as the complexification of `Tate K m`. -/
@[expose] def toExt [Algebra K ℂ] : Tate K m →ₗ[K] TateC m := Algebra.linearMap K ℂ

instance [Algebra K ℂ] : Module.BaseChange K (Tate K m) ℂ (TateC m) where
  toLinearMap := toExt K m
  isBaseChange' := IsBaseChange.linearMap K ℂ

@[simp]
theorem ι_eq [Algebra K ℂ] : ι K ℂ (M := Tate K m) (M' := TateC m) = toExt K m := (rfl)

/-- Complex conjugation on `TateC m`. -/
@[expose] def conj : TateC m ≃ₗ⋆[ℂ] TateC m := starLinearEquiv ℂ (A := ℂ)

/-- The complex conjugation of the complexification `TateC m` of `Tate K m` is `star`. -/
theorem conj_eq [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] :
    Module.BaseChange.conj K (Tate K m) (VC := TateC m) = conj m := by
  refine LinearEquiv.toLinearMap_injective (Module.BaseChange.conj_unique _ fun v ↦ ?_).symm
  -- `conj m` is `star` and `toExt K m` is `algebraMap K ℂ`, as `TateC m = ℂ`.
  exact Complex.conj_algebraMap (K := K) v

instance : WeightFiltration K (Tate K m) :=
  .ofMonotone (fun k ↦ if -2 * m ≤ k then ⊤ else ⊥) (IsMixedHodgeTriple.monotone_ite_le _)
    ⟨-2 * m - 1, ite_eq_right (by omega)⟩ ⟨-2 * m, ite_eq_left le_rfl⟩

instance : HodgeFiltration (TateC m) :=
  .ofAntitone (fun p ↦ if p ≤ -m then ⊤ else ⊥) (IsMixedHodgeTriple.antitone_ite_le _)
    ⟨-m, ite_eq_left le_rfl⟩ ⟨-m + 1, ite_eq_right (by omega)⟩

@[simp]
theorem W_eq (k : ℤ) : WeightFiltration.W K (Tate K m) k = if -2 * m ≤ k then ⊤ else ⊥ := (rfl)

@[simp]
theorem F_eq (p : ℤ) : HodgeFiltration.F (TateC m) p = if p ≤ -m then ⊤ else ⊥ := (rfl)

variable [Algebra K ℂ]

theorem span_ι_top :
    Submodule.span ℂ (ι K ℂ '' ((⊤ : Submodule K (Tate K m)) : Set (Tate K m))) =
      (⊤ : Submodule ℂ (TateC m)) := by
  -- `ι K ℂ 1 = 1` in `TateC m = ℂ`, and a `ℂ`-submodule of `ℂ` containing `1` is `⊤`.
  have h1 : (1 : ℂ) ∈ Submodule.span ℂ
      ((ι K ℂ : Tate K m →ₗ[K] TateC m) '' ((⊤ : Submodule K (Tate K m)) : Set (Tate K m))) :=
    Submodule.subset_span ⟨(1 : K), trivial, map_one (algebraMap K ℂ)⟩
  exact (Ideal.eq_top_iff_one (α := ℂ) _).2 h1

theorem WC_eq (k : ℤ) :
    WeightFiltration.WC K (Tate K m) (TateC m) k = if -2 * m ≤ k then ⊤ else ⊥ := by
  rw [WeightFiltration.WC_def, W_eq]
  split_ifs
  · exact span_ι_top K m
  · simp

instance : IsComplexMixedHodge K (Tate K m) (TateC m) (HodgeFiltration.F _) where
  triple := by
    rw [show WeightFiltration.WC K (Tate K m) (TateC m) = _ from funext (WC_eq K m),
      show HodgeFiltration.F (TateC m) = _ from funext (F_eq m)]
    exact IsMixedHodgeTriple.tate m

end Tate

namespace Tate

variable (K : Type*) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] (m : ℤ)

theorem Fbar_eq (p : ℤ) :
    HodgeFiltration.Fbar K (Tate K m) (TateC m) p = if p ≤ -m then ⊤ else ⊥ := by
  rw [HodgeFiltration.Fbar_def, F_eq]
  split_ifs
  · rw [Submodule.map_top, LinearEquiv.range]
  · rw [Submodule.map_bot]

instance : IsMixedHodge K (Tate K m) (TateC m) where
  triple := by
    rw [show WeightFiltration.WC K (Tate K m) (TateC m) = _ from funext (WC_eq K m),
      show HodgeFiltration.F (TateC m) = _ from funext (F_eq m),
      show HodgeFiltration.Fbar K (Tate K m) (TateC m) = _ from funext (Fbar_eq K m)]
    exact IsMixedHodgeTriple.tate m

end Tate

end MixedHodge

end
