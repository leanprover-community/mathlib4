/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.HodgeTheory.Complex.Defs

/-!
# Mixed Hodge structures

A mixed Hodge structure over a field `K → ℝ` (typically `ℚ` or `ℝ`) is a `K`-vector space `V` with
an increasing weight filtration `W`, together with a decreasing Hodge filtration `F` on its
complexification `VC`, such that `F` and its complex conjugate are `k`-opposed on each graded
piece `gr^W_k`.

## Main definitions

* `IsMixedHodge K V VC` : the triple `(weightC, F, conjF)` satisfies the axioms of a mixed Hodge
  triple.

Morphisms of mixed Hodge structures are `MixedHodgeHom K V VC V' VC'`; they automatically respect
the conjugate filtrations (`MixedHodgeHom.map_conjF_le`).

## Main statements

* `isMixedHodge_iff_isComplexMixedHodge` : a mixed Hodge structure is the same as a complex mixed
  Hodge structure whose opposite filtration is the conjugate of `F`.

## References

* [P. Deligne, *Théorie de Hodge II*, §2.3][deligne_hodge2]
* [C. Peters, J. Steenbrink, *Mixed Hodge Structures*, Chapter 3][peters_steenbrink2008]
-/

public section

open ComplexModel (ι)

/-- A **mixed Hodge structure** over a field `K → ℝ`: a `K`-vector space `V` with
complexification `VC`, weight filtration on `V`, and Hodge filtration on `VC`, such that the
triple `(weightC, F, conjF)` is a mixed Hodge triple, where `conjF` is the complex conjugate of
`F`. -/
class IsMixedHodge (K V VC : Type*) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [Complexification K V VC] [WeightFiltration K V] [HodgeFiltration VC] : Prop where
  /-- The triple `(weightC, F, conjF)` satisfies the mixed Hodge structure axioms. -/
  triple : IsMixedHodgeTriple (ComplexModel.weightC K V) (HodgeFiltration.F VC)
    (Complexification.conjF K V)

variable {K V VC V' VC' : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [Complexification K V VC] [WeightFiltration K V] [HodgeFiltration VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']
  [IsScalarTower K ℂ VC'] [Complexification K V' VC'] [WeightFiltration K V']
  [HodgeFiltration VC']

theorem isMixedHodge_iff_isComplexMixedHodge :
    IsMixedHodge K V VC ↔ IsComplexMixedHodge K V VC (Complexification.conjF K V) :=
  ⟨fun h ↦ ⟨h.triple⟩, fun h ↦ ⟨h.triple⟩⟩

namespace MixedHodgeHom

/-- A morphism of mixed Hodge structures respects the conjugate Hodge filtrations. -/
theorem map_conjF_le (f : MixedHodgeHom K V VC V' VC') (p : ℤ) :
    (Complexification.conjF K V p).map f.toComplex ≤ Complexification.conjF K V' p :=
  Complexification.map_conjF_le f.toComplex_ι (f.map_F_le p)

/-- A morphism of mixed Hodge structures, as a morphism of complex mixed Hodge structures with
the conjugate filtrations as opposite filtrations. -/
@[expose] def toComplexMixedHodgeHom (f : MixedHodgeHom K V VC V' VC') :
    ComplexMixedHodgeHom K V VC V' VC' (Complexification.conjF K V)
      (Complexification.conjF K V') :=
  ⟨f, f.map_conjF_le⟩

@[simp]
theorem coe_toComplexMixedHodgeHom (f : MixedHodgeHom K V VC V' VC') :
    ⇑f.toComplexMixedHodgeHom = f := rfl

/-- The complexification of a morphism of mixed Hodge structures is a morphism of the underlying
triples. -/
theorem toIsTripleHom (f : MixedHodgeHom K V VC V' VC') :
    IsTripleHom (ComplexModel.weightC K V) (HodgeFiltration.F VC) (Complexification.conjF K V)
      (ComplexModel.weightC K V') (HodgeFiltration.F VC') (Complexification.conjF K V')
      f.toComplex :=
  f.toComplexMixedHodgeHom.toIsTripleHom

end MixedHodgeHom

end
