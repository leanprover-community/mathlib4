/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Basic

import Mathlib.CategoryTheory.GuitartExact.Prod
import Mathlib.CategoryTheory.Localization.Prod

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Product of derivability structures

In this file, we show that the external product of two left/right derivability
structures is also a derivability structure (at least when we assume that
the properties of morphisms that are involved contain identities).

The behavior of derivability structures with respect to products of categories
was not studied in the paper {cite "KahnMaltsiniotis2008"}[Kahn–Maltsiniotis 2008]: it was remarked
in 2023 by the author of this file (see also §5.3.4 in
{cite "riou-2025"}[_Formalization of derived categories_]). This observation was a significant
motivation for the formalization of derivability structures (see the files
`Mathlib/Algebra/Homology/DerivedCategory/DerivabilityStructureInjectives.lean` and
`Mathlib/AlgebraicTopology/ModelCategory/DerivabilityStructureCofibrant.lean` for two examples,
in homological algebra and in homotopical algebra), because it allows not only
to derive functors "in one variable" but also to derive functors in several
variables (e.g. the tensor product as a bifunctor).

## References

* {cite "KahnMaltsiniotis2008"}[B. Kahn, G. Maltsiniotis, _Structures de dérivabilité_]
* {cite "riou-2025"}[J. Riou, _Formalization of derived categories in Lean/mathlib_]
-/

@[expose] public section

namespace CategoryTheory

open Category Localization

variable {C₁ D₁ C₂ D₂ : Type*}
  [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {W₁ : MorphismProperty C₁} {W₁' : MorphismProperty D₁}
  {W₂ : MorphismProperty C₂} {W₂' : MorphismProperty D₂}

namespace LocalizerMorphism

variable (Φ₁ : LocalizerMorphism W₁ W₁') (Φ₂ : LocalizerMorphism W₂ W₂')
  [W₁.ContainsIdentities] [W₂.ContainsIdentities]
  [W₁'.ContainsIdentities] [W₂'.ContainsIdentities]

instance [Φ₁.IsRightDerivabilityStructure] [Φ₂.IsRightDerivabilityStructure] :
    (Φ₁.prod Φ₂).IsRightDerivabilityStructure := by
  let e₁ := (Φ₁.catCommSq W₁.Q W₁'.Q).iso
  let e₂ := (Φ₂.catCommSq W₂.Q W₂'.Q).iso
  rw [(Φ₁.prod Φ₂).isRightDerivabilityStructure_iff (W₁.Q.prod W₂.Q) (W₁'.Q.prod W₂'.Q)
    ((Φ₁.localizedFunctor W₁.Q W₁'.Q).prod (Φ₂.localizedFunctor W₂.Q W₂'.Q))
    (NatIso.prod e₁ e₂)]
  exact inferInstanceAs <| TwoSquare.GuitartExact (TwoSquare.prod e₁.hom e₂.hom)

instance [Φ₁.IsLeftDerivabilityStructure] [Φ₂.IsLeftDerivabilityStructure] :
    (Φ₁.prod Φ₂).IsLeftDerivabilityStructure := by
  let e₁ := (Φ₁.catCommSq W₁.Q W₁'.Q).iso
  let e₂ := (Φ₂.catCommSq W₂.Q W₂'.Q).iso
  rw [(Φ₁.prod Φ₂).isLeftDerivabilityStructure_iff (W₁.Q.prod W₂.Q) (W₁'.Q.prod W₂'.Q)
    ((Φ₁.localizedFunctor W₁.Q W₁'.Q).prod (Φ₂.localizedFunctor W₂.Q W₂'.Q))
    (NatIso.prod e₁ e₂)]
  exact inferInstanceAs <| TwoSquare.GuitartExact (TwoSquare.prod e₁.inv e₂.inv)

end LocalizerMorphism

end CategoryTheory
