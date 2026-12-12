module

public import Mathlib.GroupTheory.GroupAction.DomAct.Basic

variable {R : Type*} [Semiring R]

example : (inferInstance : Semiring Rᵈᵐᵃ).toNonUnitalSemiring =
    (inferInstance : NonUnitalSemiring Rᵈᵐᵃ) := by
  with_implicit rfl

example : (inferInstance : Semiring Rᵈᵃᵃ).toNonUnitalSemiring =
    (inferInstance : NonUnitalSemiring Rᵈᵃᵃ) := by
  with_implicit rfl
