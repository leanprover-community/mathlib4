module

public import Mathlib.GroupTheory.GroupAction.DomAct.Basic

variable {R : Type*} [Semiring R]

example : (inferInstance : Semiring Rᵈᵐᵃ).toNonUnitalSemiring =
    (inferInstance : NonUnitalSemiring Rᵈᵐᵃ) := by
  with_reducible_and_instances rfl

example : (inferInstance : Semiring Rᵈᵃᵃ).toNonUnitalSemiring =
    (inferInstance : NonUnitalSemiring Rᵈᵃᵃ) := by
  with_reducible_and_instances rfl
