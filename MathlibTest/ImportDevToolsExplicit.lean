module

public import Mathlib
public import ImportGraph.Lean.Environment

-- With an ordinary (non-`meta`) import of `ImportGraph.Lean.Environment`, the definition that
-- `ImportDevTools.lean` expects to be rejected is accepted. So the error there comes from Mathlib
-- importing this module as `meta`, not from `Lean.Environment.getModuleFor?` itself being `meta`.
public def importGraphExplicit (env : Lean.Environment) (name : Lean.Name) : Option Lean.Name :=
  env.getModuleFor? name
