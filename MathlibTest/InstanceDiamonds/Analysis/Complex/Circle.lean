module

public import Mathlib.Analysis.Complex.Circle

example : (inferInstance : MetricSpace Circle).toUniformSpace =
    (inferInstance : UniformSpace Circle) := by
  with_reducible_and_instances rfl
