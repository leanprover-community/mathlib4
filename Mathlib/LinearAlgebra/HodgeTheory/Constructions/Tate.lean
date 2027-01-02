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
type `(-m, -m)`. Its underlying `K`-vector space is `MixedHodge.Tate K m := K`, with
complexification `MixedHodge.TateC m := ℂ` via `algebraMap K ℂ`. For `K → ℝ`, its conjugation is
complex conjugation (`Module.BaseChange.conjₛₗ_tate`).

## Main definitions

* `MixedHodge.Tate K m`, `MixedHodge.TateC m` : the type synonyms, with `W_k = ⊤` iff `-2m ≤ k`
  and `F^p = ⊤` iff `p ≤ -m` (both `⊥` otherwise).
* `MixedHodge.Tate.linearEquiv K m : K ≃ₗ[K] Tate K m`, `MixedHodge.TateC.linearEquiv m` :
  the identifications with `K` and `ℂ`.
* `IsComplexMixedHodge K (Tate K m) (TateC m) (HodgeFiltration.F _)` and
  `IsMixedHodge K (Tate K m) (TateC m)`.

## Main statements

* `WeightFiltration.W_tate`, `WeightFiltration.WC_tate`, `HodgeFiltration.F_tate`,
  `HodgeFiltration.Fbar_tate` : the filtrations.
* `Module.BaseChange.ι_tate`, `Module.BaseChange.conjₛₗ_tate` (and their `_symm` versions) : the
  structure map and conjugation.

## Implementation notes

`Tate K m` and `TateC m` are definitionally `K` and `ℂ`. Lemmas are stated through the
identifications `Tate.linearEquiv` and `TateC.linearEquiv`, so that `simp` never changes the
carrier type.

For `K = ℂ`, the two `Module ℂ (TateC m)` instances (the one for `ℂ` and the one coming from
`Algebra K ℂ`) agree only up to unfolding instances, not reducibly. Complex mixed Hodge structures
over `K = ℂ` are not the intended use.

## References

* [P. Deligne, *Théorie de Hodge II*, 2.1.13][deligne_hodge2]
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

instance [Algebra K ℂ] : Module.BaseChange K (Tate K m) ℂ (TateC m) where
  toLinearMap := Algebra.linearMap K ℂ
  isBaseChange' := IsBaseChange.linearMap K ℂ

/-- The identification of `K` with `Tate K m`. -/
def linearEquiv : K ≃ₗ[K] Tate K m := .refl K K

/-- Not a `simp` lemma, as it changes the carrier type. -/
theorem linearEquiv_apply (k : K) : linearEquiv K m k = k := (rfl)

/-- Not a `simp` lemma, as it changes the carrier type. -/
theorem linearEquiv_symm_apply (x : Tate K m) : (linearEquiv K m).symm x = x := (rfl)

/-- The Tate weight filtration: `W_k = ⊤` if `-2m ≤ k`, and `⊥` otherwise. -/
instance : WeightFiltration K (Tate K m) :=
  have h := IsMixedHodgeTriple.tate (α := Submodule K (Tate K m)) m
  .ofMonotone _ h.monotone_W h.exists_W_eq_bot h.exists_W_eq_top

/-- The Tate Hodge filtration: `F^p = ⊤` if `p ≤ -m`, and `⊥` otherwise. -/
instance : HodgeFiltration (TateC m) :=
  have h := IsMixedHodgeTriple.tate (α := Submodule ℂ (TateC m)) m
  .ofAntitone _ h.antitone_F h.exists_F_eq_top h.exists_F_eq_bot

end Tate

/-- The identification of `ℂ` with `TateC m`. -/
def TateC.linearEquiv (m : ℤ) : ℂ ≃ₗ[ℂ] TateC m := .refl ℂ ℂ

/-- Not a `simp` lemma, as it changes the carrier type. -/
theorem TateC.linearEquiv_apply (m : ℤ) (z : ℂ) : TateC.linearEquiv m z = z := (rfl)

/-- Not a `simp` lemma, as it changes the carrier type. -/
theorem TateC.linearEquiv_symm_apply (m : ℤ) (x : TateC m) : (TateC.linearEquiv m).symm x = x :=
  (rfl)

end MixedHodge

open MixedHodge

section

variable (K : Type*) [Field K] (m : ℤ)

/-- The structure map `Tate K m → TateC m` is `algebraMap K ℂ`. -/
@[simp]
theorem Module.BaseChange.ι_tate [Algebra K ℂ] (k : K) :
    (ι K ℂ (Tate.linearEquiv K m k) : TateC m) = TateC.linearEquiv m (algebraMap K ℂ k) := (rfl)

/-- The structure map `Tate K m → TateC m` is `algebraMap K ℂ`. -/
@[simp]
theorem Module.BaseChange.ι_tate_symm [Algebra K ℂ] (x : Tate K m) :
    (TateC.linearEquiv m).symm (ι K ℂ x : TateC m) =
      algebraMap K ℂ ((Tate.linearEquiv K m).symm x) := (rfl)

@[simp]
theorem WeightFiltration.W_tate (k : ℤ) :
    W K (Tate K m) k = if -(2 * m) ≤ k then ⊤ else ⊥ := (rfl)

@[simp]
theorem HodgeFiltration.F_tate (p : ℤ) :
    F (TateC m) p = if p ≤ -m then ⊤ else ⊥ := (rfl)

@[simp]
theorem WeightFiltration.WC_tate [Algebra K ℂ] (k : ℤ) :
    WC K (Tate K m) (TateC m) k = if -(2 * m) ≤ k then ⊤ else ⊥ := by
  split_ifs with h
  · exact WC_eq_top (by simp only [W_tate, h, ↓reduceIte])
  · exact WC_eq_bot (by simp only [W_tate, h, ↓reduceIte])

/-- The Tate object is a complex mixed Hodge structure, with opposite filtration `F`. -/
instance [Algebra K ℂ] :
    IsComplexMixedHodge K (Tate K m) (TateC m) (HodgeFiltration.F _) where
  triple := by
    rw [show WeightFiltration.WC K (Tate K m) (TateC m) = _ from
        funext (WeightFiltration.WC_tate K m),
      show HodgeFiltration.F (TateC m) = _ from funext (HodgeFiltration.F_tate m)]
    exact IsMixedHodgeTriple.tate m

variable [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

/-- The complex conjugation of the complexification `TateC m` of `Tate K m` is complex
conjugation. -/
@[simp]
theorem Module.BaseChange.conjₛₗ_tate (z : ℂ) :
    conjₛₗ K (Tate K m) (TateC.linearEquiv m z) = TateC.linearEquiv m (starRingEnd ℂ z) := by
  have : (conjₛₗ K (Tate K m) (VC := TateC m)).toLinearMap =
      ((starLinearEquiv ℂ (A := ℂ)).toLinearMap : TateC m →ₛₗ[starRingEnd ℂ] TateC m) :=
    (conjₛₗ_unique (K := K) (V := Tate K m) _ fun v ↦ Complex.conj_algebraMap (K := K) v).symm
  exact congr($this z)

/-- The complex conjugation of the complexification `TateC m` of `Tate K m` is complex
conjugation. -/
@[simp]
theorem Module.BaseChange.conjₛₗ_tate_symm (x : TateC m) :
    (TateC.linearEquiv m).symm (conjₛₗ K (Tate K m) x) =
      starRingEnd ℂ ((TateC.linearEquiv m).symm x) := by
  rw [LinearEquiv.symm_apply_eq, ← conjₛₗ_tate K m, LinearEquiv.apply_symm_apply]

@[simp]
theorem HodgeFiltration.Fbar_tate (p : ℤ) :
    Fbar K (Tate K m) (TateC m) p = if p ≤ -m then ⊤ else ⊥ := by
  rw [Fbar_def, F_tate]
  split_ifs
  · rw [Submodule.map_top, LinearEquiv.range]
  · rw [Submodule.map_bot]

/-- The Tate object is a mixed Hodge structure. -/
instance : IsMixedHodge K (Tate K m) (TateC m) := by
  rw [isMixedHodge_iff_isComplexMixedHodge,
    show HodgeFiltration.Fbar K (Tate K m) (TateC m) = HodgeFiltration.F (TateC m) from
      funext fun p ↦ by simp]
  infer_instance

end
