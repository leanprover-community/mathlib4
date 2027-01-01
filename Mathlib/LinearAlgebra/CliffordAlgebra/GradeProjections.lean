/-
Copyright (c) 2027 Rodrigo Roy Gómez-Mendoza. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Roy Gómez-Mendoza
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even

/-!
# Grade-involution idempotent projections on Clifford algebras

When `2` is invertible in `R`, this file constructs the orthogonal idempotent linear projections
`CliffordAlgebra.evenProj Q` and `CliffordAlgebra.oddProj Q` onto the even subalgebra `even Q`
and odd submodule `evenOdd Q 1`, proving decomposition (`evenProj_add_oddProj`), membership,
idempotence, mutual orthogonality, fixed-point properties, and commutation with `involute` and
`reverse`.
-/

@[expose] public section

namespace CliffordAlgebra

section GradeProjections

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

/-- The linear projection `x ↦ ⅟2 • (x + involute x)` onto the even subalgebra `even Q`. -/
def evenProj : CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q :=
  (⅟(2 : R)) • (LinearMap.id + involute.toLinearMap)

/-- The linear projection `x ↦ ⅟2 • (x - involute x)` onto the odd submodule `evenOdd Q 1`. -/
def oddProj : CliffordAlgebra Q →ₗ[R] CliffordAlgebra Q :=
  (⅟(2 : R)) • (LinearMap.id - involute.toLinearMap)

theorem evenProj_apply (x : CliffordAlgebra Q) :
    evenProj Q x = (⅟(2 : R)) • (x + involute x) :=
  rfl

theorem oddProj_apply (x : CliffordAlgebra Q) :
    oddProj Q x = (⅟(2 : R)) • (x - involute x) :=
  rfl

@[simp]
theorem evenProj_add_oddProj (x : CliffordAlgebra Q) :
    evenProj Q x + oddProj Q x = x := by
  rw [evenProj_apply, oddProj_apply, ← smul_add,
    show (x + involute x) + (x - involute x) = (2 : R) • x by rw [two_smul]; abel,
    smul_smul, invOf_mul_self, one_smul]

@[simp]
theorem evenProj_sub_oddProj (x : CliffordAlgebra Q) :
    evenProj Q x - oddProj Q x = involute x := by
  rw [evenProj_apply, oddProj_apply, ← smul_sub,
    show (x + involute x) - (x - involute x) = (2 : R) • involute x by rw [two_smul]; abel,
    smul_smul, invOf_mul_self, one_smul]

theorem evenProj_mem_even (x : CliffordAlgebra Q) : evenProj Q x ∈ even Q := by
  rw [evenProj_apply]
  have htop : x ∈ evenOdd Q 0 ⊔ evenOdd Q 1 := by
    rw [(evenOdd_isCompl Q).sup_eq_top]
    trivial
  obtain ⟨e, he, o, ho, rfl⟩ := Submodule.mem_sup.mp htop
  rw [map_add, involute_eq_of_mem_even he, involute_eq_of_mem_odd ho,
    show e + o + (e + -o) = (2 : R) • e by rw [two_smul]; abel,
    smul_smul, invOf_mul_self, one_smul]
  exact he

theorem oddProj_mem_evenOdd (x : CliffordAlgebra Q) : oddProj Q x ∈ evenOdd Q 1 := by
  rw [oddProj_apply]
  have htop : x ∈ evenOdd Q 0 ⊔ evenOdd Q 1 := by
    rw [(evenOdd_isCompl Q).sup_eq_top]
    trivial
  obtain ⟨e, he, o, ho, rfl⟩ := Submodule.mem_sup.mp htop
  rw [map_add, involute_eq_of_mem_even he, involute_eq_of_mem_odd ho,
    show e + o - (e + -o) = (2 : R) • o by rw [two_smul]; abel,
    smul_smul, invOf_mul_self, one_smul]
  exact ho

@[simp]
theorem evenProj_involute (x : CliffordAlgebra Q) :
    evenProj Q (involute x) = evenProj Q x := by
  rw [evenProj_apply, evenProj_apply, involute_involute, add_comm]

@[simp]
theorem oddProj_involute (x : CliffordAlgebra Q) :
    oddProj Q (involute x) = -oddProj Q x := by
  rw [oddProj_apply, oddProj_apply, involute_involute, ← smul_neg, neg_sub]

@[simp]
theorem involute_evenProj (x : CliffordAlgebra Q) : involute (evenProj Q x) = evenProj Q x :=
  involute_eq_of_mem_even (evenProj_mem_even Q x)

@[simp]
theorem involute_oddProj (x : CliffordAlgebra Q) : involute (oddProj Q x) = -oddProj Q x :=
  involute_eq_of_mem_odd (oddProj_mem_evenOdd Q x)

@[simp]
theorem evenProj_evenProj (x : CliffordAlgebra Q) :
    evenProj Q (evenProj Q x) = evenProj Q x := by
  rw [evenProj_apply, involute_evenProj, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

@[simp]
theorem oddProj_oddProj (x : CliffordAlgebra Q) :
    oddProj Q (oddProj Q x) = oddProj Q x := by
  rw [oddProj_apply, involute_oddProj, sub_neg_eq_add, ← two_smul R, smul_smul,
    invOf_mul_self, one_smul]

@[simp]
theorem evenProj_oddProj (x : CliffordAlgebra Q) : evenProj Q (oddProj Q x) = 0 := by
  rw [evenProj_apply, involute_oddProj, add_neg_cancel, smul_zero]

@[simp]
theorem oddProj_evenProj (x : CliffordAlgebra Q) : oddProj Q (evenProj Q x) = 0 := by
  rw [oddProj_apply, involute_evenProj, sub_self, smul_zero]

@[simp]
theorem evenProj_comp_evenProj : (evenProj Q).comp (evenProj Q) = evenProj Q :=
  LinearMap.ext (evenProj_evenProj Q)

@[simp]
theorem oddProj_comp_oddProj : (oddProj Q).comp (oddProj Q) = oddProj Q :=
  LinearMap.ext (oddProj_oddProj Q)

@[simp]
theorem evenProj_comp_oddProj : (evenProj Q).comp (oddProj Q) = 0 :=
  LinearMap.ext (evenProj_oddProj Q)

@[simp]
theorem oddProj_comp_evenProj : (oddProj Q).comp (evenProj Q) = 0 :=
  LinearMap.ext (oddProj_evenProj Q)

theorem evenProj_eq_self_of_mem_even {x : CliffordAlgebra Q} (hx : x ∈ even Q) :
    evenProj Q x = x := by
  rw [evenProj_apply, involute_eq_of_mem_even hx, ← two_smul R, smul_smul,
    invOf_mul_self, one_smul]

theorem oddProj_eq_self_of_mem_odd {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 1) :
    oddProj Q x = x := by
  rw [oddProj_apply, involute_eq_of_mem_odd hx, sub_neg_eq_add, ← two_smul R, smul_smul,
    invOf_mul_self, one_smul]

@[simp]
theorem reverse_evenProj (x : CliffordAlgebra Q) :
    reverse (evenProj Q x) = evenProj Q (reverse x) := by
  rw [evenProj_apply, evenProj_apply, map_smul, map_add, reverse_involute]

@[simp]
theorem reverse_oddProj (x : CliffordAlgebra Q) :
    reverse (oddProj Q x) = oddProj Q (reverse x) := by
  rw [oddProj_apply, oddProj_apply, map_smul, map_sub, reverse_involute]

end GradeProjections

end CliffordAlgebra
