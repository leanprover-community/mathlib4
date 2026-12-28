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
piece $\mathrm{gr}^{W_ℂ}_k$ of the complexified weight filtration.

## Main definitions

* `IsMixedHodge K V VC` : the triple $(W_ℂ, F, \bar F)$ satisfies the axioms of a mixed Hodge
  triple.

Morphisms of mixed Hodge structures are `MixedHodgeHom K V VC V' VC'`; they automatically respect
the conjugate filtrations (`MixedHodgeHom.map_Fbar_le`).

## Main statements

* `isMixedHodge_iff_isComplexMixedHodge` : a mixed Hodge structure is the same as a complex mixed
  Hodge structure whose opposite filtration is the conjugate of `F`.

## References

* [P. Deligne, *Théorie de Hodge II*, §2.3][deligne_hodge2]
* [C. Peters, J. Steenbrink, *Mixed Hodge Structures*, Chapter 3][peters_steenbrink2008]
-/

public section

open Module.BaseChange (ι)

/-- A **mixed Hodge structure** over a field `K → ℝ`: a `K`-vector space `V` with
complexification `VC`, weight filtration on `V`, and Hodge filtration on `VC`, such that the
triple $(W_ℂ, F, \bar F)$ is a mixed Hodge triple, where $\bar F$ is the complex conjugate of
`F`. -/
class IsMixedHodge (K V VC : Type*) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
    [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [Module.BaseChange K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC] : Prop where
  /-- The triple $(W_ℂ, F, \bar F)$ satisfies the mixed Hodge structure axioms. -/
  triple : IsMixedHodgeTriple (WeightFiltration.WC K V VC) (HodgeFiltration.F VC)
    (HodgeFiltration.Fbar K V VC)

/-- The triple $(W_ℂ, F, \bar F)$ of a mixed Hodge structure is a mixed Hodge triple. -/
theorem IsMixedHodge.isMixedHodgeTriple (K V VC : Type*) [Field K] [Algebra K ℝ] [Algebra K ℂ]
    [IsScalarTower K ℝ ℂ] [AddCommGroup V] [Module K V]
    [AddCommGroup VC] [Module K VC] [Module ℂ VC] [IsScalarTower K ℂ VC]
    [Module.BaseChange K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC]
    [h : IsMixedHodge K V VC] :
    IsMixedHodgeTriple (WeightFiltration.WC K V VC) (HodgeFiltration.F VC)
      (HodgeFiltration.Fbar K V VC) :=
  h.triple

variable {K V VC V' VC' : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [AddCommGroup VC] [Module K VC] [Module ℂ VC]
  [IsScalarTower K ℂ VC] [Module.BaseChange K V ℂ VC] [WeightFiltration K V] [HodgeFiltration VC]
  [AddCommGroup V'] [Module K V'] [AddCommGroup VC'] [Module K VC'] [Module ℂ VC']
  [IsScalarTower K ℂ VC'] [Module.BaseChange K V' ℂ VC'] [WeightFiltration K V']
  [HodgeFiltration VC']

/-- A mixed Hodge structure is the same as a complex mixed Hodge structure whose opposite
filtration is the conjugate Hodge filtration $\bar F$. -/
theorem isMixedHodge_iff_isComplexMixedHodge :
    IsMixedHodge K V VC ↔ IsComplexMixedHodge K V VC (HodgeFiltration.Fbar K V VC) :=
  ⟨fun h ↦ ⟨h.triple⟩, fun h ↦ ⟨h.triple⟩⟩

namespace MixedHodgeHom

/-- A morphism of mixed Hodge structures respects the conjugate Hodge filtrations. -/
theorem map_Fbar_le (f : MixedHodgeHom K V VC V' VC') (p : ℤ) :
    (HodgeFiltration.Fbar K V VC p).map f.toComplex ≤ HodgeFiltration.Fbar K V' VC' p :=
  HodgeFiltration.map_Fbar_le f.toComplex_ι (f.map_F_le p)

/-- A morphism of mixed Hodge structures, as a morphism of complex mixed Hodge structures with
the conjugate filtrations as opposite filtrations. -/
def toComplexMixedHodgeHom (f : MixedHodgeHom K V VC V' VC') :
    ComplexMixedHodgeHom K V VC V' VC' (HodgeFiltration.Fbar K V VC)
      (HodgeFiltration.Fbar K V' VC') :=
  ⟨f, f.map_Fbar_le⟩

@[simp]
theorem coe_toComplexMixedHodgeHom (f : MixedHodgeHom K V VC V' VC') :
    ⇑f.toComplexMixedHodgeHom = f := (rfl)

@[simp]
theorem toMixedHodgeHom_toComplexMixedHodgeHom (f : MixedHodgeHom K V VC V' VC') :
    f.toComplexMixedHodgeHom.toMixedHodgeHom = f := (rfl)

/-- The complexification of a morphism of mixed Hodge structures is a morphism of the underlying
triples. -/
theorem isMixedHodgeTripleHom_toComplex (f : MixedHodgeHom K V VC V' VC') :
    IsMixedHodgeTripleHom (WeightFiltration.WC K V VC) (HodgeFiltration.F VC)
      (HodgeFiltration.Fbar K V VC) (WeightFiltration.WC K V' VC') (HodgeFiltration.F VC')
      (HodgeFiltration.Fbar K V' VC') f.toComplex :=
  f.toComplexMixedHodgeHom.isMixedHodgeTripleHom_toComplex

end MixedHodgeHom

end
