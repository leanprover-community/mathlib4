/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Germs of Algebra-Valued Functions

Let `l` be a filter on a type `α`. Two functions `α → A` have the same germ along `l` if they agree
eventually along `l`; for example, if `l` is the neighborhood filter of a point, germs are germs in
the usual sense. If `A` is an `R`-algebra, then the ring of germs `Germ l A` is an `R`-algebra, and
the map sending a function to its germ is an algebra homomorphism `Filter.Germ.coeAlgHom`.
-/

@[expose] public section

namespace Filter.Product

variable {α R' : Type*} {A : α → Type*} {l : Filter α} [CommSemiring R']
  [∀ i, Semiring (A i)] [∀ i, Algebra R' (A i)]

instance instAlgebra : Algebra R' (Product l A) where
  algebraMap := (coeRingHom l).comp (algebraMap R' ((x : α) → A x))
  commutes' r x := inductionOn x fun f ↦ congrArg ofFun (Algebra.commutes r f)
  smul_def' r x := inductionOn x fun f ↦ congrArg ofFun (Algebra.smul_def r f)

theorem algebraMap_apply (r : R') :
    algebraMap R' (Product l A) r = ofFun (algebraMap R' ((x : α) → A x) r) :=
  rfl

variable (R' l) in
/-- The algebra homomorphism mapping a function to its germ. -/
def coeAlgHom : ((x : α) → A x) →ₐ[R'] Product l A where
  __ := coeRingHom l
  commutes' _ := rfl

@[simp]
theorem coe_coeAlgHom : (coeAlgHom R' l : ((x : α) → A x) → Product l A) = ofFun := rfl

end Filter.Product
