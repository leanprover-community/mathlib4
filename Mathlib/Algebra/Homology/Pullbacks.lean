/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.MorphismProperty.Limits

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Monomorphisms
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Quasi-isomorphisms that are also mono are stable under cobase change

In this file, we show that if `C` is an abelian category, then
`(monomorphisms _ ⊓ quasiIso C c)` is stable under cobase change
and `(epimorphisms _ ⊓ quasiIso C c)` is stable under base change.

-/

public section

open CategoryTheory Limits MorphismProperty

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {K L M : HomologicalComplex C c}

instance : (monomorphisms _ ⊓ quasiIso C c).IsStableUnderCobaseChange where
  of_isPushout := by
    intro _ _ _ _ f g f' g' sq ⟨_, _⟩
    have : Mono f' := (monomorphisms _).of_isPushout sq inferInstance
    have := isIso_cokernel_map_of_isPushout sq.flip
    exact ⟨inferInstance,
      (ShortComplex.cokernelSequence_shortExact f').quasiIso_f
        (Acyclic.of_iso ((ShortComplex.cokernelSequence_shortExact f).acyclic_X₃ (by assumption))
          (asIso (cokernel.map f f' g g' sq.w)))⟩

instance : (epimorphisms _ ⊓ quasiIso C c).IsStableUnderBaseChange where
  of_isPullback := by
    intro _ _ _ _ f g f' g' sq ⟨_, _⟩
    have : Epi g' := (epimorphisms _).of_isPullback sq inferInstance
    have := isIso_kernel_map_of_isPullback sq.flip
    exact ⟨inferInstance,
      (ShortComplex.kernelSequence_shortExact g').quasiIso_g
        (Acyclic.of_iso ((ShortComplex.kernelSequence_shortExact g).acyclic_X₁ (by assumption))
          (asIso (kernel.map g' g f' f sq.flip.w)).symm)⟩

instance (f : K ⟶ L) (g : K ⟶ M) [Mono f] [QuasiIso f] : QuasiIso (pushout.inr f g) :=
  ((monomorphisms _ ⊓ quasiIso C c).of_isPushout (IsPushout.of_hasPushout f g).flip
    ⟨inferInstance, inferInstance⟩).2

instance (f : K ⟶ L) (g : K ⟶ M) [Mono f] [QuasiIso f] : QuasiIso (pushout.inl g f) :=
  ((monomorphisms _ ⊓ quasiIso C c).of_isPushout (.of_hasPushout g f)
    ⟨inferInstance, inferInstance⟩).2

instance (f : K ⟶ L) (g : M ⟶ L) [Epi f] [QuasiIso f] : QuasiIso (pullback.fst g f) :=
  ((epimorphisms _ ⊓ quasiIso C c).of_isPullback (IsPullback.of_hasPullback g f).flip
    ⟨inferInstance, inferInstance⟩).2

instance (f : K ⟶ L) (g : M ⟶ L) [Epi f] [QuasiIso f] : QuasiIso (pullback.snd f g) :=
  ((epimorphisms _ ⊓ quasiIso C c).of_isPullback (.of_hasPullback f g)
    ⟨inferInstance, inferInstance⟩).2

end HomologicalComplex
