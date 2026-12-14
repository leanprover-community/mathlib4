/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Attaching a leaf to `F₄` or `G₂`

## Main results

* `Matrix.not_isFiniteCartan_addLeaf_F₄`: `addLeaf F₄ u a b` is not a finite Cartan matrix.
* `Matrix.not_isFiniteCartan_addLeaf_G₂`: `addLeaf G₂ u a b` is not a finite Cartan matrix.
-/

public section

open Function CartanMatrix

namespace Matrix

-- TODO Upgrade this to `(addLeaf F₄ k a b).IsFiniteCartan ↔ a = 0 ∧ b = 0`
theorem not_isFiniteCartan_addLeaf_F₄ (k : Fin 4) {a b : ℤ} (ha : a ≠ 0) :
    ¬ (addLeaf F₄ k a b).IsFiniteCartan := by
  fin_cases k
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![2, 3, 2, 1]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![1, 2, 1, 0]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![0, 2, 2, 1]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![2, 4, 3, 2]

-- TODO Upgrade this to `(addLeaf G₂ k a b).IsFiniteCartan ↔ a = 0 ∧ b = 0`
theorem not_isFiniteCartan_addLeaf_G₂ (k : Fin 2) {a b : ℤ} (ha : a ≠ 0) :
    ¬ (addLeaf G₂ k a b).IsFiniteCartan := by
  fin_cases k
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![2, 1]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![3, 2]

end Matrix
